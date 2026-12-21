"""Experiment E20: Bounded-State Information Compression.

This module implements the E20 experiment framework, comparing:
  1. Brute-force enumeration
  2. Existing T4 implementation (genfunc.py:treewidth_dp_coeffs)
  3. New bounded-state DP (bounded_dp.py:bounded_dp_coeffs)

Across adversarial graph families designed to test the treewidth complexity claim:
  - Star graphs (treewidth 1, high degree center)
  - Path graphs (treewidth 1)
  - Cycle graphs (treewidth 2)
  - Grid graphs (treewidth k for k×k grid)
  - Random bounded-treewidth formulas
  - Dense graphs (high treewidth)
  - Formulas with repeated/contradictory literals
  - Formulas with empty clauses
  - Disconnected components

For each instance, we measure:
  - Number of variables (n), clauses (m)
  - Treewidth upper bound (min-fill)
  - Peak DP states for each method
  - Runtime and memory usage
  - Exactness against brute force

The central hypothesis: there may exist classes of SAT instances for which
exponentially many partial assignments can be represented by a much smaller
collection of mathematically equivalent states, while preserving all information
required for exact satisfiability evaluation.
"""
from __future__ import annotations

import random
import time
from dataclasses import dataclass, field

from .instances import Instance, random_ksat, low_treewidth
from .geometry import primal_graph, min_fill_order
from .genfunc import brute_force_coeffs, treewidth_dp_coeffs
from .bounded_dp import bounded_dp_coeffs, bounded_dp_sat


@dataclass
class E20Result:
    name: str
    family: str
    n: int
    m: int
    treewidth_ub: int
    # Brute force
    brute_coeffs: list[int] | None = None
    brute_nsat: int = 0
    brute_seconds: float = 0.0
    # T4 (old)
    t4_coeffs: list[int] | None = None
    t4_nsat: int = 0
    t4_peak_states: int = 0
    t4_seconds: float = 0.0
    # Bounded DP (new)
    bd_coeffs: list[int] | None = None
    bd_nsat: int = 0
    bd_peak_states: int = 0
    bd_peak_scope: int = 0
    bd_seconds: float = 0.0
    # Comparison
    t4_matches_brute: bool = False
    bd_matches_brute: bool = False
    t4_explosion_factor: float = 0.0
    bd_ratio_to_bound: float = 0.0
    # SAT decision
    bd_sat: bool = False
    bd_sat_peak: int = 0
    bd_sat_seconds: float = 0.0
    # Metadata
    seed: int = 0
    notes: str = ""


# ---------------------------------------------------------------------------
# Adversarial instance generators
# ---------------------------------------------------------------------------

def make_star_instance(n: int, seed: int = 0) -> Instance:
    """Star graph: center variable 1, leaves 2..n. Treewidth = 1."""
    rng = random.Random(seed)
    clauses = []
    for leaf in range(2, n + 1):
        center_lit = 1 if rng.random() < 0.5 else -1
        leaf_lit = leaf if rng.random() < 0.5 else -leaf
        clauses.append([center_lit, leaf_lit])
    return Instance(f"star_n{n}", "star", n, clauses, seed)


def make_path_instance(n: int, seed: int = 0) -> Instance:
    """Path graph: 1-2-3-...-n. Treewidth = 1."""
    rng = random.Random(seed)
    clauses = []
    for i in range(1, n):
        lit1 = i if rng.random() < 0.5 else -i
        lit2 = i + 1 if rng.random() < 0.5 else -(i + 1)
        clauses.append([lit1, lit2])
    return Instance(f"path_n{n}", "path", n, clauses, seed)


def make_cycle_instance(n: int, seed: int = 0) -> Instance:
    """Cycle graph: 1-2-...-n-1. Treewidth = 2."""
    rng = random.Random(seed)
    clauses = []
    for i in range(1, n):
        lit1 = i if rng.random() < 0.5 else -i
        lit2 = i + 1 if rng.random() < 0.5 else -(i + 1)
        clauses.append([lit1, lit2])
    lit1 = n if rng.random() < 0.5 else -n
    lit2 = 1 if rng.random() < 0.5 else -1
    clauses.append([lit1, lit2])
    return Instance(f"cycle_n{n}", "cycle", n, clauses, seed)


def make_grid_instance(k: int, seed: int = 0) -> Instance:
    """k×k grid graph. Treewidth = k."""
    rng = random.Random(seed)
    n = k * k
    def var(r: int, c: int) -> int:
        return r * k + c + 1
    clauses = []
    for r in range(k):
        for c in range(k - 1):
            lit1 = var(r, c) if rng.random() < 0.5 else -var(r, c)
            lit2 = var(r, c + 1) if rng.random() < 0.5 else -var(r, c + 1)
            clauses.append([lit1, lit2])
    for r in range(k - 1):
        for c in range(k):
            lit1 = var(r, c) if rng.random() < 0.5 else -var(r, c)
            lit2 = var(r + 1, c) if rng.random() < 0.5 else -var(r + 1, c)
            clauses.append([lit1, lit2])
    return Instance(f"grid_{k}x{k}", "grid", n, clauses, seed)


def make_dense_instance(n: int, density: float = 0.5, seed: int = 0) -> Instance:
    """Dense graph: each pair of variables connected with probability `density`."""
    rng = random.Random(seed)
    clauses = []
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1):
            if rng.random() < density:
                lit1 = i if rng.random() < 0.5 else -i
                lit2 = j if rng.random() < 0.5 else -j
                clauses.append([lit1, lit2])
    return Instance(f"dense_n{n}_d{density}", "dense", n, clauses, seed)


def make_duplicate_heavy_instance(n: int, k: int = 5, seed: int = 0) -> Instance:
    """Many duplicate clauses on the same variables."""
    rng = random.Random(seed)
    clauses = []
    base = [1, 2, 3] if n >= 3 else [1, 2]
    for _ in range(k):
        clauses.append(base[:])
    for i in range(1, n + 1):
        clauses.append([i, -i])  # tautology
    return Instance(f"dup_n{n}_k{k}", "duplicate", n, clauses, seed)


def make_contradictory_instance(n: int, seed: int = 0) -> Instance:
    """Formulas with contradictory unit clauses (x_i and ¬x_i)."""
    clauses = []
    for i in range(1, n + 1):
        clauses.append([i])
        clauses.append([-i])
    return Instance(f"contrad_n{n}", "contradictory", n, clauses, seed)


def make_disconnected_instance(n: int, seed: int = 0) -> Instance:
    """Two disconnected components."""
    rng = random.Random(seed)
    half = n // 2
    clauses = []
    for _ in range(half):
        vs = rng.sample(range(1, half + 1), min(3, half))
        clauses.append([v if rng.random() < 0.5 else -v for v in vs])
    for _ in range(n - half):
        vs = rng.sample(range(half + 1, n + 1), min(3, n - half))
        clauses.append([v if rng.random() < 0.5 else -v for v in vs])
    return Instance(f"disconn_n{n}", "disconnected", n, clauses, seed)


def make_empty_clause_instance(n: int, seed: int = 0) -> Instance:
    """Formula with empty clauses mixed with normal clauses."""
    rng = random.Random(seed)
    clauses = [[]]  # One empty clause (always violated)
    for _ in range(n):
        vs = rng.sample(range(1, n + 1), min(3, n))
        clauses.append([v if rng.random() < 0.5 else -v for v in vs])
    return Instance(f"empty_n{n}", "empty_clause", n, clauses, seed)


def make_high_frontier_low_tw_instance(n: int, window: int = 3, seed: int = 0) -> Instance:
    """Low-treewidth formula with many clauses per window (high clause density)."""
    rng = random.Random(seed)
    clauses = []
    for _ in range(3 * n):
        start = rng.randint(0, n - window)
        vs = rng.sample(range(start + 1, start + window + 1), min(3, window))
        clauses.append([v if rng.random() < 0.5 else -v for v in vs])
    return Instance(f"highfront_n{n}_w{window}", "high_frontier", n, clauses, seed)


# ---------------------------------------------------------------------------
# Comparison utilities
# ---------------------------------------------------------------------------

def compare_coeffs(a: list[int] | None, b: list[int] | None) -> bool:
    """Compare coefficient lists, padding with zeros."""
    if a is None or b is None:
        return False
    width = max(len(a), len(b))
    a = a + [0] * (width - len(a))
    b = b + [0] * (width - len(b))
    return a == b


def run_e20_instance(inst: Instance, use_brute: bool = True) -> E20Result:
    """Run all methods on a single instance and collect results."""
    order, tw = min_fill_order(primal_graph(inst))
    
    result = E20Result(
        name=inst.name,
        family=inst.family,
        n=inst.n,
        m=len(inst.clauses),
        treewidth_ub=tw,
        seed=inst.seed,
    )
    
    # Brute force (only for small n)
    if use_brute and inst.n <= 20:
        bf = brute_force_coeffs(inst)
        result.brute_coeffs = bf.coeffs
        result.brute_nsat = bf.nsat
        result.brute_seconds = bf.seconds
    
    # T4 (old implementation)
    try:
        t4 = treewidth_dp_coeffs(inst)
        result.t4_coeffs = t4.coeffs
        result.t4_nsat = t4.nsat
        result.t4_peak_states = t4.peak_states
        result.t4_seconds = t4.seconds
    except Exception as e:
        result.notes += f"T4 error: {e}; "
    
    # Bounded DP (new implementation)
    try:
        bd = bounded_dp_coeffs(inst)
        result.bd_coeffs = bd.coeffs
        result.bd_nsat = bd.nsat
        result.bd_peak_states = bd.peak_states
        result.bd_peak_scope = bd.peak_scope_size
        result.bd_seconds = bd.seconds
    except Exception as e:
        result.notes += f"Bounded DP error: {e}; "
    
    # SAT decision via bounded DP
    try:
        is_sat, peak, secs, _ = bounded_dp_sat(inst)
        result.bd_sat = is_sat
        result.bd_sat_peak = peak
        result.bd_sat_seconds = secs
    except Exception as e:
        result.notes += f"Bounded DP SAT error: {e}; "
    
    # Comparisons
    if result.brute_coeffs is not None:
        result.t4_matches_brute = compare_coeffs(result.t4_coeffs, result.brute_coeffs)
        result.bd_matches_brute = compare_coeffs(result.bd_coeffs, result.brute_coeffs)
    
    # Explosion factors
    if tw > 0:
        bound = 2 ** tw
        if result.t4_peak_states > 0:
            result.t4_explosion_factor = result.t4_peak_states / bound
        if result.bd_peak_states > 0:
            result.bd_ratio_to_bound = result.bd_peak_states / bound
    else:
        result.t4_explosion_factor = float(result.t4_peak_states)
        result.bd_ratio_to_bound = float(result.bd_peak_states)
    
    return result


def run_e20_suite(seed: int = 42, quick: bool = False) -> list[E20Result]:
    """Run E20 on all adversarial families."""
    results = []
    
    # Determine sizes based on quick mode
    if quick:
        star_ns = [5, 8, 10]
        path_ns = [5, 8, 10]
        cycle_ns = [5, 8, 10]
        grid_ks = [2, 3]
        dense_ns = [6, 8]
        dup_ns = [4, 6]
        contrad_ns = [3, 5]
        disconn_ns = [6, 8]
        empty_ns = [4, 6]
        highfront_ns = [8, 10]
        random_ns = [5, 6]
    else:
        star_ns = [5, 8, 10, 12, 15]
        path_ns = [5, 8, 10, 12, 15, 20]
        cycle_ns = [5, 8, 10, 12, 15, 20]
        grid_ks = [2, 3, 4]
        dense_ns = [6, 8, 10]
        dup_ns = [4, 6, 8]
        contrad_ns = [3, 5, 7]
        disconn_ns = [6, 8, 10, 12]
        empty_ns = [4, 6, 8]
        highfront_ns = [8, 10, 12]
        random_ns = [5, 6, 7, 8]
    
    # Star graphs (treewidth 1, should show T4 explosion)
    for n in star_ns:
        inst = make_star_instance(n, seed)
        results.append(run_e20_instance(inst, use_brute=(n <= 15)))
    
    # Path graphs (treewidth 1)
    for n in path_ns:
        inst = make_path_instance(n, seed)
        results.append(run_e20_instance(inst, use_brute=(n <= 15)))
    
    # Cycle graphs (treewidth 2)
    for n in cycle_ns:
        inst = make_cycle_instance(n, seed)
        results.append(run_e20_instance(inst, use_brute=(n <= 15)))
    
    # Grid graphs (treewidth k)
    for k in grid_ks:
        inst = make_grid_instance(k, seed)
        results.append(run_e20_instance(inst, use_brute=(k * k <= 16)))
    
    # Dense graphs (high treewidth)
    for n in dense_ns:
        inst = make_dense_instance(n, 0.5, seed)
        results.append(run_e20_instance(inst, use_brute=(n <= 10)))
    
    # Duplicate-heavy formulas
    for n in dup_ns:
        inst = make_duplicate_heavy_instance(n, 5, seed)
        results.append(run_e20_instance(inst, use_brute=(n <= 10)))
    
    # Contradictory formulas
    for n in contrad_ns:
        inst = make_contradictory_instance(n, seed)
        results.append(run_e20_instance(inst, use_brute=(n <= 10)))
    
    # Disconnected components
    for n in disconn_ns:
        inst = make_disconnected_instance(n, seed)
        results.append(run_e20_instance(inst, use_brute=(n <= 12)))
    
    # Empty clauses
    for n in empty_ns:
        inst = make_empty_clause_instance(n, seed)
        results.append(run_e20_instance(inst, use_brute=(n <= 10)))
    
    # High-frontier, low-treewidth
    for n in highfront_ns:
        inst = make_high_frontier_low_tw_instance(n, 3, seed)
        results.append(run_e20_instance(inst, use_brute=(n <= 10)))
    
    # Random 3-SAT
    for n in random_ns:
        m = int(4.26 * n)
        inst = random_ksat(n, m, seed)
        results.append(run_e20_instance(inst, use_brute=(n <= 10)))
    
    # Low-treewidth random
    for n in random_ns:
        inst = low_treewidth(n, int(4.0 * n), seed, window=4)
        results.append(run_e20_instance(inst, use_brute=(n <= 10)))
    
    return results


def results_to_rows(results: list[E20Result]) -> list[dict]:
    """Convert E20Result list to CSV rows."""
    rows = []
    for r in results:
        row = {
            "name": r.name,
            "family": r.family,
            "n": r.n,
            "m": r.m,
            "treewidth_ub": r.treewidth_ub,
            "seed": r.seed,
            "brute_nsat": r.brute_nsat if r.brute_coeffs is not None else "",
            "brute_seconds": r.brute_seconds if r.brute_coeffs is not None else "",
            "t4_nsat": r.t4_nsat if r.t4_coeffs is not None else "",
            "t4_peak_states": r.t4_peak_states if r.t4_coeffs is not None else "",
            "t4_seconds": r.t4_seconds if r.t4_coeffs is not None else "",
            "t4_matches_brute": r.t4_matches_brute if r.brute_coeffs is not None else "",
            "t4_explosion_factor": round(r.t4_explosion_factor, 2) if r.t4_coeffs is not None else "",
            "bd_nsat": r.bd_nsat if r.bd_coeffs is not None else "",
            "bd_peak_states": r.bd_peak_states if r.bd_coeffs is not None else "",
            "bd_peak_scope": r.bd_peak_scope if r.bd_coeffs is not None else "",
            "bd_seconds": r.bd_seconds if r.bd_coeffs is not None else "",
            "bd_matches_brute": r.bd_matches_brute if r.brute_coeffs is not None else "",
            "bd_ratio_to_bound": round(r.bd_ratio_to_bound, 2) if r.bd_coeffs is not None else "",
            "bd_sat": r.bd_sat,
            "bd_sat_peak": r.bd_sat_peak,
            "bd_sat_seconds": round(r.bd_sat_seconds, 6),
            "notes": r.notes,
        }
        rows.append(row)
    return rows


def write_e20_csv(results: list[E20Result], path: str = "datasets/e20_compression.csv"):
    """Write E20 results to CSV file."""
    import csv
    rows = results_to_rows(results)
    if not rows:
        return
    with open(path, "w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        writer.writeheader()
        writer.writerows(rows)


def print_e20_summary(results: list[E20Result]):
    """Print a summary of E20 results."""
    print("=" * 120)
    print("E20: BOUNDED-STATE INFORMATION COMPRESSION — RESULTS SUMMARY")
    print("=" * 120)
    print()
    print(f"{'Family':<20} {'n':>3} {'m':>3} {'tw':>3} {'T4_peak':>8} {'T4_expl':>8} {'BD_peak':>8} {'BD_ratio':>8} {'Match':>6}")
    print("-" * 120)
    
    for r in results:
        match = "✓" if (r.bd_matches_brute or r.brute_coeffs is None) else "✗"
        t4_expl = f"{r.t4_explosion_factor:.1f}x" if r.t4_coeffs is not None else "-"
        bd_ratio = f"{r.bd_ratio_to_bound:.1f}x" if r.bd_coeffs is not None else "-"
        print(f"{r.family:<20} {r.n:>3} {r.m:>3} {r.treewidth_ub:>3} "
              f"{r.t4_peak_states if r.t4_coeffs is not None else '-':>8} {t4_expl:>8} "
              f"{r.bd_peak_states if r.bd_coeffs is not None else '-':>8} {bd_ratio:>8} {match:>6}")
    
    print()
    print("-" * 120)
    
    # Aggregate statistics
    total = len(results)
    t4_explosions = [r for r in results if r.t4_explosion_factor > 2.0]
    bd_explosions = [r for r in results if r.bd_ratio_to_bound > 2.0]
    bd_mismatches = [r for r in results if r.brute_coeffs is not None and not r.bd_matches_brute]
    t4_mismatches = [r for r in results if r.brute_coeffs is not None and not r.t4_matches_brute]
    
    print(f"Total instances: {total}")
    print(f"  T4 explosion >2x over bound: {len(t4_explosions)}")
    print(f"  Bounded DP explosion >2x over bound: {len(bd_explosions)}")
    print(f"  Bounded DP mismatches vs brute force: {len(bd_mismatches)}")
    print(f"  T4 mismatches vs brute force: {len(t4_mismatches)}")
    
    if t4_explosions:
        max_expl = max(t4_explosions, key=lambda r: r.t4_explosion_factor)
        print(f"  Worst T4 explosion: {max_expl.family} n={max_expl.n} "
              f"({max_expl.t4_explosion_factor:.1f}x over 2^tw={2**max_expl.treewidth_ub})")
    
    if bd_mismatches:
        print(f"  ⚠️  Bounded DP MISMATCHES: {[r.name for r in bd_mismatches]}")
    
    print()
    print("=" * 120)


if __name__ == "__main__":
    import sys
    quick = "--quick" in sys.argv
    results = run_e20_suite(quick=quick)
    print_e20_summary(results)
    write_e20_csv(results)
    print(f"\nResults written to datasets/e20_compression.csv ({len(results)} rows)")
