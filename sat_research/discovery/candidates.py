"""Seeded representation evaluators for the discovery engine."""
from __future__ import annotations

import ast
import copy
import itertools
import math
import random
import time
from dataclasses import replace
from typing import Any

import numpy as np

from ..geometry import signed_incidence_matrix
from ..instances import Instance, enumerate_solutions, solve
from .registry import CandidateRegistry, CandidateSpec
from .types import Candidate, CandidateEvaluation


def tensor_network_nsat(inst: Instance, candidate: Candidate) -> CandidateEvaluation:
    """Evaluate exact #SAT by contracting clause tensors over Boolean variables."""
    del candidate
    preprocess_start = time.perf_counter()
    clauses = inst.clauses
    if any(len(clause) == 0 for clause in clauses):
        elapsed = time.perf_counter() - preprocess_start
        return CandidateEvaluation(
            prediction=0,
            target="nsat",
            preprocessing_seconds=elapsed,
            total_seconds=elapsed,
            details={"empty_clause": True, "exact_nsat": True},
        )

    variables = sorted({abs(lit) for clause in clauses for lit in clause})
    if any(variable < 1 or variable > inst.n for variable in variables):
        raise ValueError("clause variable outside Instance.n")
    free_variables = inst.n - len(variables)
    labels = {variable: index for index, variable in enumerate(variables)}
    tensors: list[np.ndarray] = []
    operands: list[Any] = []
    for clause in clauses:
        clause_variables = sorted({abs(lit) for lit in clause})
        tensor = np.zeros((2,) * len(clause_variables), dtype=np.int64)
        for bits in itertools.product((0, 1), repeat=len(clause_variables)):
            assignment = dict(zip(clause_variables, bits))
            tensor[bits] = int(any(
                assignment[abs(lit)] == int(lit > 0) for lit in clause
            ))
        tensors.append(tensor)
        operands.extend([tensor, [labels[variable] for variable in clause_variables]])
    preprocessing_seconds = time.perf_counter() - preprocess_start

    solving_start = time.perf_counter()
    if operands:
        contracted = np.einsum(*operands, [], optimize=True)
        nsat = int(contracted) * (1 << free_variables)
    else:
        nsat = 1 << inst.n
    solving_seconds = time.perf_counter() - solving_start
    representation_size = sum(int(tensor.size) for tensor in tensors)
    return CandidateEvaluation(
        prediction=nsat,
        target="nsat",
        representation_size=representation_size,
        operations=None,
        preprocessing_seconds=preprocessing_seconds,
        solving_seconds=solving_seconds,
        decoding_seconds=0.0,
        total_seconds=preprocessing_seconds + solving_seconds,
        details={
            "backend": "numpy.einsum",
            "exact_nsat": True,
            "free_variables": free_variables,
            "tensor_count": len(tensors),
            "materialized_tensor_entries": representation_size,
            "operation_metric": "operations_not_available_not_total_contraction_work",
            "exponential_contraction": True,
        },
    )


def algebraic_features(inst: Instance) -> dict[str, float]:
    """Compute signed-matrix invariants without using ground truth."""
    matrix = signed_incidence_matrix(inst)
    if matrix.size == 0:
        gram = np.zeros((inst.n, inst.n), dtype=float)
    else:
        gram = matrix.T @ matrix
    gram_squared = gram @ gram
    row_sums = matrix.sum(axis=1) if matrix.shape[0] else np.zeros(0)
    col_sums = matrix.sum(axis=0) if matrix.shape[1] else np.zeros(0)
    rank = np.linalg.matrix_rank(matrix) if matrix.size else 0
    return {
        "gram_trace": float(np.trace(gram)),
        "gram_trace_sq": float(np.trace(gram_squared)),
        "rank": float(rank),
        "frobenius_norm": float(np.linalg.norm(matrix)),
        "row_sum_abs_max": float(np.max(np.abs(row_sums))) if row_sums.size else 0.0,
        "col_sum_abs_max": float(np.max(np.abs(col_sums))) if col_sums.size else 0.0,
        "signed_col_sum_sq": float(np.sum(col_sums * col_sums)),
        "clause_ratio": float(len(inst.clauses) / max(inst.n, 1)),
    }


def evaluate_expression(expression: str, features: dict[str, float]) -> float:
    """Evaluate a restricted arithmetic expression without Python eval."""
    tree = ast.parse(expression, mode="eval")

    def visit(node: ast.AST) -> float:
        if isinstance(node, ast.Expression):
            return visit(node.body)
        if isinstance(node, ast.Name) and node.id in features:
            return float(features[node.id])
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
            if isinstance(node.value, bool):
                raise ValueError("Boolean constants are not supported")
            return float(node.value)
        if isinstance(node, ast.BinOp):
            left = visit(node.left)
            right = visit(node.right)
            if isinstance(node.op, ast.Add):
                return left + right
            if isinstance(node.op, ast.Sub):
                return left - right
            if isinstance(node.op, ast.Mult):
                return left * right
            if isinstance(node.op, ast.Div):
                return left / right
            raise ValueError("unsupported arithmetic operator")
        if isinstance(node, ast.UnaryOp):
            value = visit(node.operand)
            if isinstance(node.op, ast.USub):
                return -value
            if isinstance(node.op, ast.UAdd):
                return value
            raise ValueError("unsupported unary operator")
        raise ValueError("unsupported expression syntax")

    value = float(visit(tree))
    if not math.isfinite(value):
        raise ValueError("expression produced a non-finite value")
    return value


BASE_FEATURES = (
    "gram_trace",
    "gram_trace_sq",
    "rank",
    "row_sum_abs_max",
    "col_sum_abs_max",
    "signed_col_sum_sq",
    "clause_ratio",
)


def expression_pool() -> list[str]:
    """Generate a small algebraic expression grammar for symbolic regression."""
    expressions = list(BASE_FEATURES)
    for left, right in itertools.combinations(BASE_FEATURES, 2):
        expressions.extend([
            f"({left} + {right})",
            f"({left} - {right})",
        ])
    expressions.extend([
        "gram_trace_sq / (gram_trace + 1.0)",
        "signed_col_sum_sq / (gram_trace + 1.0)",
        "rank / (gram_trace + 1.0)",
    ])
    return expressions


def _sat_label(inst: Instance) -> bool:
    if inst.n <= 16:
        return len(enumerate_solutions(inst)) > 0
    return solve(copy.deepcopy(inst), count=False).status == "SAT"


def _threshold_candidates(values: list[float]) -> list[float]:
    unique = sorted(set(float(value) for value in values))
    if not unique:
        return [0.0]
    if len(unique) == 1:
        value = unique[0]
        return [value - 1.0, value, value + 1.0]
    points = [
        math.nextafter(unique[0], -math.inf),
        math.nextafter(unique[-1], math.inf),
    ]
    points.extend(unique)
    points.extend((left + right) / 2.0 for left, right in zip(unique, unique[1:]))
    return sorted(set(points))


def _fit_threshold(values: list[float], labels: list[bool]) -> tuple[int, float, str]:
    best_key: tuple[int, str, float] | None = None
    best: tuple[int, float, str] | None = None
    for direction in ("above", "below"):
        for threshold in _threshold_candidates(values):
            if direction == "above":
                predictions = [value >= threshold for value in values]
            else:
                predictions = [value <= threshold for value in values]
            error = sum(
                int(prediction != label)
                for prediction, label in zip(predictions, labels)
            )
            key = (error, direction, threshold)
            if best_key is None or key < best_key:
                best_key = key
                best = (error, threshold, direction)
    if best is None:
        raise ValueError("could not fit threshold")
    return best


def fit_symbolic_regression(
    train_instances: list[Instance], candidate: Candidate
) -> tuple[Candidate, dict]:
    """Fit expression and threshold using training labels only."""
    if not train_instances:
        raise ValueError("symbolic regression requires training instances")
    excluded = set(candidate.parameters.get("excluded_expressions", []))
    if candidate.parameters.get("expressions") is not None:
        expressions = list(candidate.parameters["expressions"])
    else:
        pool = expression_pool()
        pool_size = int(candidate.parameters.get("expression_pool_size", len(pool)))
        if excluded or pool_size >= len(pool):
            expressions = pool
        else:
            seed = int(candidate.parameters.get("proposal_seed", 0))
            expressions = random.Random(seed).sample(pool, pool_size)
    expressions = [expression for expression in expressions if expression not in excluded]
    if not expressions:
        raise ValueError("symbolic regression expression pool is empty")
    labels = [_sat_label(instance) for instance in train_instances]
    features = [algebraic_features(instance) for instance in train_instances]
    best_key: tuple[int, int, str, str, float] | None = None
    best_details: dict[str, Any] = {}
    for expression in expressions:
        try:
            values = [evaluate_expression(expression, row) for row in features]
        except (ValueError, ZeroDivisionError, SyntaxError):
            continue
        error, threshold, direction = _fit_threshold(values, labels)
        key = (error, len(expression), expression, direction, threshold)
        if best_key is None or key < best_key:
            best_key = key
            best_details = {
                "expression": expression,
                "threshold": threshold,
                "direction": direction,
                "train_error": error,
                "train_size": len(train_instances),
                "expression_pool_size": len(expressions),
            }
    if best_key is None:
        raise ValueError("no valid symbolic regression expression")
    parameters = copy.deepcopy(candidate.parameters)
    parameters.update(best_details)
    fitted = replace(candidate, parameters=parameters)
    return fitted, dict(best_details)


def symbolic_regression_evaluate(
    inst: Instance, candidate: Candidate
) -> CandidateEvaluation:
    """Evaluate a fitted algebraic expression and threshold on one instance."""
    required = {"expression", "threshold", "direction"}
    if not required.issubset(candidate.parameters):
        raise ValueError("symbolic regression candidate has not been fitted")
    preprocess_start = time.perf_counter()
    features = algebraic_features(inst)
    preprocessing_seconds = time.perf_counter() - preprocess_start
    solving_start = time.perf_counter()
    expression = str(candidate.parameters["expression"])
    value = evaluate_expression(expression, features)
    threshold = float(candidate.parameters["threshold"])
    direction = str(candidate.parameters["direction"])
    if direction == "above":
        prediction = bool(value >= threshold)
    elif direction == "below":
        prediction = bool(value <= threshold)
    else:
        raise ValueError("direction must be above or below")
    solving_seconds = time.perf_counter() - solving_start
    return CandidateEvaluation(
        prediction=prediction,
        target="sat",
        representation_size=len(features),
        operations=None,
        preprocessing_seconds=preprocessing_seconds,
        solving_seconds=solving_seconds,
        decoding_seconds=0.0,
        total_seconds=preprocessing_seconds + solving_seconds,
        details={
            "expression": expression,
            "value": value,
            "threshold": threshold,
            "direction": direction,
            "train_error": candidate.parameters.get("train_error"),
            "expression_nodes": sum(isinstance(node, ast.AST) for node in ast.walk(ast.parse(expression, mode="eval"))),
            "operation_metric": "operations_not_available_not_total_linear_algebra_work",
        },
    )


def builtin_registry() -> CandidateRegistry:
    """Build the registry containing the initial representation families."""
    registry = CandidateRegistry()
    registry.register(CandidateSpec(
        kind="tensor_network_nsat",
        description="Exact clause-tensor network contraction for #SAT on small instances.",
        target="nsat",
        max_n=10,
        evaluator=tensor_network_nsat,
        exponential=True,
        conjecture="Tensor-network contraction returns the exact #SAT count on the evaluated instances.",
    ))
    registry.register(CandidateSpec(
        kind="algebraic_invariant_regression",
        description="Symbolic regression over signed-matrix algebraic invariants.",
        target="sat",
        max_n=64,
        evaluator=symbolic_regression_evaluate,
        fitter=fit_symbolic_regression,
        exponential=False,
        conjecture="The fitted algebraic-invariant threshold classifies SAT on held-out instances.",
    ))
    return registry
