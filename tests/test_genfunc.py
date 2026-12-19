from __future__ import annotations

import random
import unittest

from sat_research.genfunc import brute_force_coeffs, treewidth_dp_coeffs
from sat_research.instances import Instance


class GenFuncTests(unittest.TestCase):
    def assert_dp_matches_brute(self, inst: Instance) -> None:
        expected = brute_force_coeffs(inst).coeffs
        actual = treewidth_dp_coeffs(inst).coeffs
        width = max(len(expected), len(actual))
        expected += [0] * (width - len(expected))
        actual += [0] * (width - len(actual))
        self.assertEqual(actual, expected, inst.name)

    def test_empty_clauses_are_constant_violations(self) -> None:
        instances = [
            Instance("empty-clause-n0", "test", 0, [[]], 0),
            Instance("empty-clause-n1", "test", 1, [[]], 0),
            Instance("two-empty-clauses", "test", 2, [[], []], 0),
            Instance("empty-and-unit", "test", 2, [[], [1]], 0),
        ]
        for inst in instances:
            with self.subTest(instance=inst.name):
                self.assert_dp_matches_brute(inst)

    def test_duplicate_and_repeated_variable_clauses(self) -> None:
        instances = [
            Instance("duplicate", "test", 2, [[1, 2], [1, 2]], 0),
            Instance("repeated-variable", "test", 2, [[1, 1, -2]], 0),
            Instance("contradictory-duplicate", "test", 1, [[1], [-1], [1]], 0),
        ]
        for inst in instances:
            with self.subTest(instance=inst.name):
                self.assert_dp_matches_brute(inst)

    def test_random_small_edge_instances(self) -> None:
        rng = random.Random(7319)
        for n in range(6):
            for trial in range(12):
                clauses = []
                for _ in range(rng.randrange(8)):
                    clause = []
                    for _ in range(rng.randrange(4)):
                        if n == 0:
                            break
                        variable = rng.randrange(1, n + 1)
                        clause.append(variable if rng.random() < 0.5 else -variable)
                    clauses.append(clause)
                if clauses and trial % 3 == 0:
                    clauses.append(clauses[0][:])
                inst = Instance(f"random-{n}-{trial}", "test", n, clauses, trial)
                with self.subTest(instance=inst.name):
                    self.assert_dp_matches_brute(inst)


if __name__ == "__main__":
    unittest.main()
