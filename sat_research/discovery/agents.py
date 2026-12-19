"""Discovery, experimentation, criticism, verification, and coordination roles."""
from __future__ import annotations

import copy
import random
import time
from dataclasses import asdict
from typing import Any

from ..instances import Instance, enumerate_solutions, solve
from .registry import CandidateRegistry
from .types import (
    Candidate,
    CandidateEvaluation,
    Conjecture,
    Critique,
    DiscoveryConfig,
    ExperimentalRun,
    VerificationReport,
)
from .storage import ResultStore


def _sanitize_instance(inst: Instance) -> Instance:
    return Instance(
        name=inst.name,
        family=inst.family,
        n=inst.n,
        clauses=copy.deepcopy(inst.clauses),
        seed=inst.seed,
        params={},
    )


class DiscoveryAgent:
    """Propose and refine candidates without treating proposals as theorems."""

    def __init__(self, registry: CandidateRegistry, seed: int) -> None:
        self.registry = registry
        self.seed = seed

    def propose(
        self, round_index: int, count: int, prior: list[Candidate] | None = None
    ) -> list[Candidate]:
        candidates = list(prior or [])[:count]
        specs = self.registry.specs()
        index = len(candidates)
        while len(candidates) < count:
            used_kinds = {candidate.kind for candidate in candidates}
            available = [spec for spec in specs if spec.kind not in used_kinds]
            if available:
                spec = available[0]
            else:
                spec = specs[(round_index + index) % len(specs)]
            seed = random.Random(self.seed + round_index * 1009 + index).randrange(1 << 30)
            parameters: dict[str, Any] = {"proposal_seed": seed}
            if spec.kind == "algebraic_invariant_regression":
                parameters["expression_pool_size"] = 12
            candidates.append(Candidate(
                candidate_id=f"r{round_index:02d}-{spec.kind}-{index:02d}",
                kind=spec.kind,
                description=spec.description,
                parameters=parameters,
            ))
            index += 1
        return candidates

    def refine(
        self, candidate: Candidate, critique: Critique, fit_details: dict[str, Any]
    ) -> Candidate | None:
        if candidate.kind != "algebraic_invariant_regression":
            return None
        expression = fit_details.get("expression")
        if not expression:
            return None
        revision = candidate.revision + 1
        parameters = copy.deepcopy(candidate.parameters)
        excluded = list(parameters.get("excluded_expressions", []))
        excluded.append(expression)
        parameters["excluded_expressions"] = excluded
        parameters["proposal_seed"] = int(parameters.get("proposal_seed", 0)) + 1
        parameters["refinement_reason"] = (
            "counterexample" if critique.counterexamples else "exploration"
        )
        parameters.pop("expression", None)
        parameters.pop("threshold", None)
        parameters.pop("direction", None)
        parameters.pop("train_error", None)
        parameters.pop("train_size", None)
        return Candidate(
            candidate_id=f"{candidate.candidate_id}-ref{revision}",
            kind=candidate.kind,
            description=candidate.description,
            parameters=parameters,
            revision=revision,
            parent_id=candidate.candidate_id,
        )


class ExperimentalAgent:
    """Fit on training instances and evaluate sanitized held-out instances."""

    def __init__(self, registry: CandidateRegistry) -> None:
        self.registry = registry

    def run(
        self,
        candidate: Candidate,
        train_instances: list[Instance],
        test_instances: list[Instance],
    ) -> ExperimentalRun:
        spec = self.registry.get(candidate.kind)
        fitted = candidate
        fit_details: dict[str, Any] = {}
        fit_start = time.perf_counter()
        if spec.fitter is not None:
            try:
                fitted, fit_details = spec.fitter(
                    [_sanitize_instance(inst) for inst in train_instances], candidate
                )
            except Exception as exc:
                fit_details = {"error": str(exc)}
        fit_details["fit_seconds"] = time.perf_counter() - fit_start

        evaluations: list[CandidateEvaluation] = []
        for inst in test_instances:
            if inst.n > spec.max_n:
                evaluations.append(CandidateEvaluation(
                    prediction=None,
                    target=spec.target,
                    error=f"instance n={inst.n} exceeds candidate max_n={spec.max_n}",
                    skipped=True,
                ))
                continue
            if fit_details.get("error"):
                evaluations.append(CandidateEvaluation(
                    prediction=None,
                    target=spec.target,
                    error=f"fitting failed: {fit_details['error']}",
                ))
                continue
            safe_inst = _sanitize_instance(inst)
            start = time.perf_counter()
            try:
                evaluation = spec.evaluator(safe_inst, fitted)
                if evaluation.target != spec.target:
                    raise ValueError("evaluator target does not match registry target")
            except Exception as exc:
                evaluation = CandidateEvaluation(
                    prediction=None,
                    target=spec.target,
                    error=str(exc),
                )
            evaluation.total_seconds = time.perf_counter() - start
            evaluations.append(evaluation)
        return ExperimentalRun(
            candidate=fitted,
            evaluations=evaluations,
            fit_details=fit_details,
        )


class VerificationAgent:
    """Compute expected answers independently of candidate evaluators."""

    def __init__(self, max_enumeration_n: int) -> None:
        self.max_enumeration_n = max_enumeration_n

    def verify(self, evaluation: CandidateEvaluation, inst: Instance) -> VerificationReport:
        start = time.perf_counter()
        if evaluation.skipped:
            evaluation.verification_seconds = time.perf_counter() - start
            return VerificationReport(
                correct=None,
                expected=None,
                observed=evaluation.prediction,
                method="skipped",
                details={"evaluation_error": evaluation.error},
            )
        expected: bool | int | None = None
        method = ""
        details: dict[str, Any] = {}
        try:
            if inst.n <= self.max_enumeration_n:
                nsat = len(enumerate_solutions(inst))
                expected = nsat if evaluation.target == "nsat" else nsat > 0
                method = "exhaustive-enumeration"
                solved = solve(copy.deepcopy(inst), count=False)
                solver_agreement = (solved.status == "SAT") == (nsat > 0)
                details["nsat"] = nsat
                details["solver_agreement"] = solver_agreement
                if not solver_agreement:
                    method += "-solver-mismatch"
            else:
                solved = solve(copy.deepcopy(inst), count=False)
                if evaluation.target == "sat":
                    expected = solved.status == "SAT"
                    method = "glucose3+certificate"
                else:
                    method = "exact-count-unavailable"
        except Exception as exc:
            method = "ground-truth-error"
            details["ground_truth_error"] = str(exc)

        observed = evaluation.prediction
        if (
            evaluation.skipped
            or evaluation.error
            or observed is None
            or expected is None
            or method.endswith("solver-mismatch")
        ):
            correct = None
        elif evaluation.target == "sat":
            correct = isinstance(observed, bool) and observed == expected
        else:
            correct = (
                isinstance(observed, int)
                and not isinstance(observed, bool)
                and observed == expected
            )
        evaluation.verification_seconds = time.perf_counter() - start
        details["evaluation_error"] = evaluation.error
        return VerificationReport(
            correct=correct,
            expected=expected,
            observed=observed,
            method=method,
            details=details,
        )


class CriticAgent:
    """Identify counterexamples and limitations in candidate evidence."""

    def __init__(self, registry: CandidateRegistry) -> None:
        self.registry = registry

    def review(
        self,
        run: ExperimentalRun,
        test_instances: list[Instance],
        reports: list[VerificationReport],
    ) -> Critique:
        spec = self.registry.get(run.candidate.kind)
        counterexamples: list[dict[str, Any]] = []
        weaknesses: list[str] = []
        for inst, evaluation, report in zip(test_instances, run.evaluations, reports):
            if report.correct is False:
                counterexamples.append({
                    "instance": inst.name,
                    "expected": report.expected,
                    "observed": report.observed,
                    "method": report.method,
                })
            elif report.correct is None:
                weaknesses.append(f"unverified evaluation on {inst.name}")
            if evaluation.error:
                weaknesses.append(f"evaluation error on {inst.name}: {evaluation.error}")
        if run.fit_details.get("error"):
            weaknesses.append(f"fitting error: {run.fit_details['error']}")
        if spec.exponential:
            weaknesses.append("exact contraction may be exponential; no complexity advantage is inferred")
        if spec.target == "sat":
            weaknesses.append("threshold classification does not certify UNSAT")
        if not counterexamples:
            weaknesses.append("no counterexample found in this finite test set; not a proof")
        return Critique(
            candidate_id=run.candidate.candidate_id,
            counterexamples=counterexamples,
            weaknesses=weaknesses,
        )


class ResearchCoordinator:
    """Run rounds, consolidate evidence, and track falsifiable conjectures."""

    def __init__(
        self,
        registry: CandidateRegistry,
        discovery: DiscoveryAgent,
        experimental: ExperimentalAgent,
        verification: VerificationAgent,
        critic: CriticAgent,
    ) -> None:
        self.registry = registry
        self.discovery = discovery
        self.experimental = experimental
        self.verification = verification
        self.critic = critic

    def run(
        self,
        config: DiscoveryConfig,
        train_instances: list[Instance],
        test_instances: list[Instance],
        store: ResultStore,
    ) -> dict[str, Any]:
        records: list[dict[str, Any]] = []
        conjectures: list[Conjecture] = []
        pending: list[Candidate] = []
        for round_index in range(config.rounds):
            candidates = self.discovery.propose(
                round_index, config.candidates_per_round, prior=pending
            )
            pending = []
            for candidate in candidates:
                run = self.experimental.run(candidate, train_instances, test_instances)
                reports = [
                    self.verification.verify(evaluation, inst)
                    for evaluation, inst in zip(run.evaluations, test_instances)
                ]
                critique = self.critic.review(run, test_instances, reports)
                conjecture = self._make_conjecture(
                    round_index, candidate, run, test_instances, reports
                )
                conjectures.append(conjecture)
                records.append({
                    "round": round_index,
                    "proposed_candidate": asdict(candidate),
                    "fitted_candidate": asdict(run.candidate),
                    "fit_details": run.fit_details,
                    "instances": [
                        {
                            "name": inst.name,
                            "family": inst.family,
                            "n": inst.n,
                            "m": len(inst.clauses),
                            "clauses": inst.clauses,
                        }
                        for inst in test_instances
                    ],
                    "evaluations": [asdict(evaluation) for evaluation in run.evaluations],
                    "verifications": [asdict(report) for report in reports],
                    "critique": asdict(critique),
                    "conjecture": asdict(conjecture),
                })
                if round_index + 1 < config.rounds:
                    refined = self.discovery.refine(candidate, critique, run.fit_details)
                    if refined is not None:
                        pending.append(refined)
            pending = pending[:config.candidates_per_round]
        summary = {
            "run_id": config.run_id,
            "rounds": config.rounds,
            "candidate_runs": len(records),
            "evaluations": sum(len(record["evaluations"]) for record in records),
            "verified_correct": sum(
                report["correct"] is True
                for record in records
                for report in record["verifications"]
            ),
            "counterexamples": sum(
                len(record["critique"]["counterexamples"]) for record in records
            ),
            "conjecture_statuses": {
                status: sum(conjecture.status == status for conjecture in conjectures)
                for status in sorted({conjecture.status for conjecture in conjectures})
            },
        }
        summary["output_dir"] = str(store.run_dir)
        store.write_run(config, records, conjectures, summary)
        return summary

    def _make_conjecture(
        self,
        round_index: int,
        candidate: Candidate,
        run: ExperimentalRun,
        test_instances: list[Instance],
        reports: list[VerificationReport],
    ) -> Conjecture:
        spec = self.registry.get(candidate.kind)
        if any(report.correct is False for report in reports):
            status = "refuted"
        elif reports and all(report.correct is True for report in reports):
            status = "experimentally_supported"
        else:
            status = "open"
        evidence = [
            {
                "instance": inst.name,
                "expected": report.expected,
                "observed": report.observed,
                "correct": report.correct,
                "method": report.method,
            }
            for inst, report in zip(test_instances, reports)
        ]
        return Conjecture(
            conjecture_id=f"conj-r{round_index:02d}-{candidate.candidate_id}",
            candidate_id=candidate.candidate_id,
            statement=(
                f"{spec.conjecture} Scope: evaluated held-out instances only; "
                "this is not a general theorem."
            ),
            status=status,
            evidence=evidence,
        )
