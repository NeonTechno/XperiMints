"""Tests for E20: Bounded-State Information Compression."""
from __future__ import annotations

import random
import unittest

from sat_research.instances import Instance, random_ksat
from sat_research.geometry import primal_graph, min_fill_order
from sat_research.genfunc import brute_force_coeffs, treewidth_dp_coeffs
from sat_research.bounded_dp import bounded_dp_coeffs, bounded_dp_sat
from sat_research.e20_compression import (
    make_star_instance, make_path_instance, make_cycle_instance, make_grid_instance,
    make_dense_instance, make_duplicate_heavy_instance, make_contradictory_instance,
    make_disconnected_instance, make_empty_clause_instance, make_high_frontier_low_tw_instance,
    compare_coeffs, run_e20_instance,
)


class TestBoundedDPExactness(unittest.TestCase):
    """The bounded DP must produce exactly the same coefficients as brute force."""

    def assert_matches_brute(self, inst: Instance) -> None:
        bf = brute_force_coeffs(inst)
        bd = bounded_dp_coeffs(inst)
        self.assertTrue(
            compare_coeffs(bf.coeffs, bd.coeffs),
            f"Mismatch on {inst.name}: brute={bf.coeffs}, bounded={bd.coeffs}",
        )
        self.assertEqual(bf.nsat, bd.nsat, f"NSAT mismatch on {inst.name}")

    def test_star_graphs(self) -> None:
        for n in [3, 5, 8, 10]:
            with self.subTest(n=n):
                self.assert_matches_brute(make_star_instance(n, seed=42))

    def test_path_graphs(self) -> None:
        for n in [3, 5, 8, 10, 12]:
            with self.subTest(n=n):
                self.assert_matches_brute(make_path_instance(n, seed=42))

    def test_cycle_graphs(self) -> None:
        for n in [3, 5, 8, 10]:
            with self.subTest(n=n):
                self.assert_matches_brute(make_cycle_instance(n, seed=42))

    def test_grid_graphs(self) -> None:
        for k in [2, 3]:
            with self.subTest(k=k):
                self.assert_matches_brute(make_grid_instance(k, seed=42))

    def test_dense_graphs(self) -> None:
        for n in [4, 6, 8]:
            with self.subTest(n=n):
                self.assert_matches_brute(make_dense_instance(n, 0.5, seed=42))

    def test_duplicate_clauses(self) -> None:
        for n in [3, 5, 6]:
            with self.subTest(n=n):
                self.assert_matches_brute(make_duplicate_heavy_instance(n, 5, seed=42))

    def test_contradictory_clauses(self) -> None:
        for n in [2, 3, 5]:
            with self.subTest(n=n):
                self.assert_matches_brute(make_contradictory_instance(n, seed=42))

    def test_disconnected_components(self) -> None:
        for n in [4, 6, 8, 10]:
            with self.subTest(n=n):
                self.assert_matches_brute(make_disconnected_instance(n, seed=42))

    def test_empty_clauses(self) -> None:
        for n in [3, 5, 6]:
            with self.subTest(n=n):
                self.assert_matches_brute(make_empty_clause_instance(n, seed=42))

    def test_high_frontier_low_tw(self) -> None:
        for n in [6, 8, 10]:
            with self.subTest(n=n):
                self.assert_matches_brute(make_high_frontier_low_tw_instance(n, 3, seed=42))

    def test_random_instances(self) -> None:
        rng = random.Random(12345)
        for trial in range(50):
            n = rng.randint(1, 6)
            m = rng.randint(0, 10)
            clauses = []
            for _ in range(m):
                if n == 0:
                    clauses.append([])
                    continue
                k = rng.randint(1, min(3, n))
                vs = rng.sample(range(1, n + 1), k)
                cl = [v if rng.random() < 0.5 else -v for v in vs]
                clauses.append(cl)
            if clauses and rng.random() < 0.2:
                clauses.append(clauses[0][:])
            if rng.random() < 0.1:
                clauses.append([])
            inst = Instance(f"rand_{trial}", "test", n, clauses, trial)
            with self.subTest(trial=trial, n=n, m=len(clauses)):
                self.assert_matches_brute(inst)

    def test_edge_cases(self) -> None:
        edge_cases = [
            Instance("n0_m0", "test", 0, [], 0),
            Instance("n0_m1_empty", "test", 0, [[]], 0),
            Instance("n1_m0", "test", 1, [], 0),
            Instance("n1_m1_pos", "test", 1, [[1]], 0),
            Instance("n1_m1_neg", "test", 1, [[-1]], 0),
            Instance("n1_m2_contrad", "test", 1, [[1], [-1]], 0),
            Instance("n2_tautology", "test", 2, [[1, -1]], 0),
            Instance("n2_duplicate", "test", 2, [[1, 2], [1, 2]], 0),
            Instance("n3_unit_chain", "test", 3, [[1], [2], [3]], 0),
        ]
        for inst in edge_cases:
            with self.subTest(instance=inst.name):
                self.assert_matches_brute(inst)


class TestBoundedDPEfficiency(unittest.TestCase):
    """The bounded DP must achieve ~2^treewidth states, unlike the old T4."""

    def test_star_graph_achieves_treewidth_bound(self) -> None:
        """On star graphs (treewidth=1), bounded DP should use ~2 states, not 2^(n-1)."""
        for n in [5, 8, 10, 12]:
            with self.subTest(n=n):
                inst = make_star_instance(n, seed=42)
                _, tw = min_fill_order(primal_graph(inst))
                self.assertEqual(tw, 1, f"Star graph should have treewidth 1, got {tw}")
                
                bd = bounded_dp_coeffs(inst)
                bound = 2 ** tw
                ratio = bd.peak_states / bound
                self.assertLessEqual(
                    ratio, 2.0,
                    f"Bounded DP on star n={n}: peak={bd.peak_states}, "
                    f"bound={bound}, ratio={ratio:.1f}x (expected ≤2x)",
                )
    
    def test_t4_explosion_on_star_graphs(self) -> None:
        """Document that the old T4 implementation explodes on star graphs."""
        explosions = []
        for n in [5, 8, 10]:
            inst = make_star_instance(n, seed=42)
            _, tw = min_fill_order(primal_graph(inst))
            t4 = treewidth_dp_coeffs(inst)
            bound = 2 ** tw
            explosion = t4.peak_states / bound
            explosions.append((n, t4.peak_states, explosion))
        
        # At least one star graph should show explosion > 2x
        self.assertTrue(
            any(e > 2.0 for _, _, e in explosions),
            f"Expected T4 explosion on star graphs, got: {explosions}",
        )
    
    def test_bounded_dp_sat_decision(self) -> None:
        """The decision version should agree with brute force."""
        for n in [3, 5, 8]:
            with self.subTest(n=n):
                inst = make_star_instance(n, seed=42)
                bf = brute_force_coeffs(inst)
                bf_sat = bf.nsat > 0
                is_sat, _, _, _ = bounded_dp_sat(inst)
                self.assertEqual(bf_sat, is_sat, f"SAT mismatch on star n={n}")


class TestE20Framework(unittest.TestCase):
    """Tests for the E20 experiment framework."""

    def test_run_e20_instance(self) -> None:
        inst = make_star_instance(5, seed=42)
        result = run_e20_instance(inst, use_brute=True)
        self.assertIsNotNone(result.brute_coeffs)
        self.assertIsNotNone(result.t4_coeffs)
        self.assertIsNotNone(result.bd_coeffs)
        self.assertTrue(result.bd_matches_brute, "Bounded DP should match brute force")
    
    def test_compare_coeffs(self) -> None:
        self.assertTrue(compare_coeffs([1, 2, 3], [1, 2, 3]))
        self.assertTrue(compare_coeffs([1, 2], [1, 2, 0, 0]))
        self.assertFalse(compare_coeffs([1, 2], [1, 3]))
        self.assertFalse(compare_coeffs(None, [1, 2]))
        self.assertFalse(compare_coeffs([1, 2], None))


if __name__ == "__main__":
    unittest.main()
