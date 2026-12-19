"""Tests for the discovery-engine scaffold."""
from __future__ import annotations

import json
import random
import tempfile
import unittest
from pathlib import Path

from sat_research.discovery.agents import (
    CriticAgent,
    DiscoveryAgent,
    ExperimentalAgent,
    ResearchCoordinator,
    VerificationAgent,
)
from sat_research.discovery.candidates import (
    builtin_registry,
    evaluate_expression,
    fit_symbolic_regression,
    symbolic_regression_evaluate,
    tensor_network_nsat,
)
from sat_research.discovery.engine import run_discovery, split_instances
from sat_research.discovery.storage import ResultStore
from sat_research.discovery.types import Candidate, CandidateEvaluation, DiscoveryConfig
from sat_research.instances import Instance, enumerate_solutions, random_ksat


class DiscoveryEvaluatorTests(unittest.TestCase):
    def test_tensor_network_matches_exhaustive_enumeration(self) -> None:
        instances = [
            Instance("empty", "test", 3, [], 0),
            Instance("empty-clause", "test", 2, [[]], 0),
            Instance("free-variable", "test", 4, [[1, -2]], 0),
            Instance("repeated-literal", "test", 2, [[1, 1, -2], [-1, 2]], 0),
        ]
        instances.extend(
            random_ksat(n, int(4.2 * n), seed)
            for n in (3, 4, 5)
            for seed in (11, 23)
        )
        candidate = Candidate("tensor", "tensor_network_nsat", "test")
        for inst in instances:
            with self.subTest(instance=inst.name):
                result = tensor_network_nsat(inst, candidate)
                self.assertEqual(result.prediction, len(enumerate_solutions(inst)))
                self.assertIsNone(result.operations)

    def test_tensor_network_randomized_exactness(self) -> None:
        rng = random.Random(20260319)
        candidate = Candidate("tensor", "tensor_network_nsat", "test")
        for n in range(7):
            for trial in range(10):
                clauses = []
                for _ in range(rng.randrange(9)):
                    clause = []
                    for _ in range(rng.randrange(4)):
                        if n == 0:
                            break
                        variable = rng.randrange(1, n + 1)
                        clause.append(variable if rng.random() < 0.5 else -variable)
                    clauses.append(clause)
                inst = Instance(f"random-{n}-{trial}", "test", n, clauses, trial)
                with self.subTest(instance=inst.name):
                    result = tensor_network_nsat(inst, candidate)
                    self.assertEqual(result.prediction, len(enumerate_solutions(inst)))

    def test_expression_evaluator_is_restricted(self) -> None:
        features = {"x": 2.0, "y": 3.0}
        self.assertEqual(evaluate_expression("(x + y) * 2", features), 10.0)
        with self.assertRaises(ValueError):
            evaluate_expression("__import__('os')", features)
        with self.assertRaises(ValueError):
            evaluate_expression("unknown + 1", features)
        with self.assertRaises(ZeroDivisionError):
            evaluate_expression("x / (y - 3)", features)

    def test_symbolic_regression_fits_and_evaluates(self) -> None:
        train = [
            Instance("sat", "test", 2, [[1, 2]], 1),
            Instance("unsat", "test", 1, [[1], [-1]], 2),
        ]
        candidate = Candidate(
            "symbolic",
            "algebraic_invariant_regression",
            "test",
            {"expressions": ["clause_ratio"], "proposal_seed": 4},
        )
        fitted, details = fit_symbolic_regression(train, candidate)
        self.assertEqual(details["train_size"], 2)
        self.assertIn("expression", fitted.parameters)
        result = symbolic_regression_evaluate(train[0], fitted)
        self.assertIsInstance(result.prediction, bool)
        self.assertIsNone(result.operations)


class DiscoveryAgentTests(unittest.TestCase):
    def test_verification_and_critic_find_counterexample(self) -> None:
        registry = builtin_registry()
        inst = random_ksat(4, 16, 11)
        evaluation = CandidateEvaluation(prediction=999, target="nsat")
        report = VerificationAgent(max_enumeration_n=8).verify(evaluation, inst)
        self.assertFalse(report.correct)
        run = ExperimentalAgent(registry).run(
            Candidate("tensor", "tensor_network_nsat", "test"), [], [inst]
        )
        run.evaluations = [evaluation]
        critique = CriticAgent(registry).review(run, [inst], [report])
        self.assertEqual(len(critique.counterexamples), 1)

    def test_experimental_agent_sanitizes_held_out_ground_truth(self) -> None:
        registry = builtin_registry()
        inst = random_ksat(4, 16, 11)
        inst.status = "UNSAT"
        inst.model = None
        inst.nsol = 0
        inst.truth_source = "deliberately-wrong-test-metadata"
        run = ExperimentalAgent(registry).run(
            Candidate("tensor", "tensor_network_nsat", "test"), [], [inst]
        )
        self.assertNotIn("error", run.evaluations[0].details)
        self.assertIsNone(run.evaluations[0].error)
        self.assertEqual(run.evaluations[0].prediction, len(enumerate_solutions(inst)))

    def test_refinement_excludes_previous_expression(self) -> None:
        registry = builtin_registry()
        discovery = DiscoveryAgent(registry, seed=11)
        candidate = Candidate(
            "symbolic",
            "algebraic_invariant_regression",
            "test",
            {"proposal_seed": 4, "expression_pool_size": 12},
        )
        refined = discovery.refine(
            candidate,
            CriticAgent(registry).review(
                ExperimentalAgent(registry).run(candidate, [], []), [], []
            ),
            {"expression": "clause_ratio"},
        )
        self.assertIsNotNone(refined)
        assert refined is not None
        self.assertEqual(refined.parent_id, candidate.candidate_id)
        self.assertEqual(refined.parameters["excluded_expressions"], ["clause_ratio"])


class DiscoveryIntegrationTests(unittest.TestCase):
    def test_end_to_end_run_writes_reproducible_artifacts(self) -> None:
        instances = [
            random_ksat(4, 16, seed)
            for seed in (11, 23, 37, 49)
        ]
        instances.extend([
            Instance("sat-chain", "equiv_chain", 3, [[-1, 2, 4], [-1, 2, -4], [1, -2, 4], [1, -2, -4], [-2, 3, 4], [-2, 3, -4], [2, -3, 4], [2, -3, -4]], 5),
            Instance("unsat-pair", "test", 1, [[1], [-1]], 6),
        ])
        with tempfile.TemporaryDirectory() as directory:
            config = DiscoveryConfig(
                seed=11,
                rounds=1,
                candidates_per_round=2,
                families=["random"],
                n_values=[4],
                instances_per_family=1,
                max_enumeration_n=8,
                output_dir=directory,
                run_id="integration",
            )
            summary = run_discovery(config, instances)
            run_dir = Path(directory) / "integration"
            self.assertTrue((run_dir / "records.jsonl").is_file())
            self.assertTrue((run_dir / "conjectures.json").is_file())
            self.assertTrue((run_dir / "manifest.json").is_file())
            records = [json.loads(line) for line in (run_dir / "records.jsonl").read_text().splitlines()]
            self.assertEqual(len(records), 2)
            self.assertEqual(summary["candidate_runs"], 2)
            self.assertEqual(summary["output_dir"], str(run_dir))
            self.assertEqual(json.loads((run_dir / "summary.json").read_text())["output_dir"], str(run_dir))
            for record in records:
                self.assertEqual(record["conjecture"]["proof_status"], "not_formalized")
                self.assertIn("not a general theorem", record["conjecture"]["statement"])

    def test_split_is_deterministic_and_nonempty(self) -> None:
        instances = [random_ksat(4, 16, seed) for seed in (11, 23, 37, 49)]
        first = split_instances(instances, 0.5, 11)
        second = split_instances(instances, 0.5, 11)
        self.assertEqual([[i.name for i in part] for part in first], [[i.name for i in part] for part in second])
        self.assertEqual(len(first[0]) + len(first[1]), len(instances))
        self.assertTrue(first[0] and first[1])


if __name__ == "__main__":
    unittest.main()
