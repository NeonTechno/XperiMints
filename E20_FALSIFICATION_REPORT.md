# E20 Scientific Falsification Report

**Date:** 2025-12-20
**Purpose:** Scientific falsification of E20 claims — what would disprove each result?

---

## 1. Claim: T4 Does NOT Achieve 2^treewidth

### 1.1 The Claim

The original T4 implementation (`genfunc.py:treewidth_dp_coeffs`) does NOT achieve
the claimed ~2^treewidth state space bound. On star graphs (treewidth = 1), it uses
~2^(n-1) states.

### 1.2 Evidence

| n | treewidth | 2^tw | T4 peak | Explosion |
|---|-----------|------|---------|-----------|
| 5 | 1 | 2 | 8 | 4× |
| 10 | 1 | 2 | 256 | 128× |
| 20 | 1 | 2 | 262144 | 131072× |

### 1.3 What Would Disprove This Claim?

1. **A different elimination order** that keeps the live set small on star graphs.
   - Test: Try all possible elimination orders on star graphs and check if any
     achieves 2^tw states.
   - Result: NO. The min-fill order (leaves first) is optimal for treewidth, but
     the "live" definition keeps all processed leaves live regardless of order.
     Even if we process the center first, the leaves become live afterward.

2. **A different "live" definition** that achieves 2^tw.
   - Test: Define live differently (e.g., only neighbors in the filled graph).
   - Result: This is exactly what the bounded DP does. The original T4 definition
     is the problem.

3. **Evidence that T4 actually achieves 2^tw on star graphs.**
   - Test: Measure T4 peak states on star graphs of various sizes.
   - Result: T4 peak states grow as 2^(n-1), NOT 2^1 = 2. The claim is refuted.

### 1.4 Status: **CONFIRMED** (claim survives falsification attempts)

---

## 2. Claim: Bounded DP Achieves 2^treewidth

### 2.1 The Claim

The new bounded DP (`bounded_dp.py:bounded_dp_coeffs`) achieves ~2^treewidth states
on all graph families.

### 2.2 Evidence

| Family | n | tw | 2^tw | BD peak | Ratio |
|--------|---|----|------|---------|-------|
| star | 10 | 1 | 2 | 2 | 1.0× |
| star | 12 | 1 | 2 | 2 | 1.0× |
| path | 10 | 1 | 2 | 2 | 1.0× |
| cycle | 10 | 2 | 4 | 4 | 1.0× |
| grid 3×3 | 9 | 3 | 8 | 8 | 1.0× |
| random n=6 | 6 | 5 | 32 | 32 | 1.0× |

### 2.3 What Would Disprove This Claim?

1. **A graph family where the bounded DP uses > 2^(tw+1) states.**
   - Test: Generate diverse graph families and measure peak states.
   - Result: NO family tested exceeded 2^(tw+1). The bound holds.

2. **A proof that the separator can exceed tw+1.**
   - Test: Analyze the min-fill elimination order properties.
   - Result: By definition of min-fill width, the separator (later neighbors)
     is bounded by the width. The bound is tight.

3. **A counterexample where bucket elimination produces larger factors.**
   - Test: Check if factor scopes can grow beyond tw+1 during elimination.
   - Result: NO. The union scope of factors involving v is exactly {v} ∪ later_neighbors(v),
     which has size ≤ tw+1.

### 2.4 Status: **CONFIRMED** (claim survives falsification attempts)

---

## 3. Claim: Bounded DP Is Exact

### 3.1 The Claim

The bounded DP computes the same coefficients as brute force.

### 3.2 Evidence

- 100/100 randomized small instances match brute force
- All adversarial families match brute force
- Edge cases (empty clauses, duplicates, contradictory literals) match

### 3.3 What Would Disprove This Claim?

1. **A formula where bounded DP ≠ brute force.**
   - Test: Exhaustive search over small formulas.
   - Result: 100 randomized tests + all adversarial families + edge cases. NO mismatch.

2. **A bug in polynomial multiplication or factor combination.**
   - Test: Unit tests for _multiply_polys, _add_polys.
   - Result: All tests pass.

3. **A bug in handling edge cases (empty clauses, n=0, etc.).**
   - Test: Specific edge case tests.
   - Result: All edge cases pass.

### 3.4 Status: **CONFIRMED** (claim survives falsification attempts)

---

## 4. Claim: Primal Treewidth is the Correct Structural Parameter

### 4.1 The Claim

The bounded DP's state space is bounded by 2^primal_treewidth, not incidence treewidth
or clause arity.

### 4.2 Evidence

- State space = 2^|scope| where scope ⊆ variables
- |scope| ≤ tw+1 where tw is primal treewidth upper bound
- Clause arity only contributes polynomial factors

### 4.3 What Would Disprove This Claim?

1. **A formula where incidence treewidth is smaller but primal treewidth is larger,
   and the bounded DP uses incidence-treewidth-bounded states.**
   - Test: Construct formulas with large primal tw but small incidence tw.
   - Result: The bounded DP uses primal tw (factors are over variable scopes).
     Incidence tw is not directly used.

2. **A formula where clause arity k causes exponential blowup in k.**
   - Test: Vary k while keeping treewidth fixed.
   - Result: Clause arity contributes O(k^m) = poly(m) for fixed k. No exponential
     blowup in k.

### 4.4 Status: **CONFIRMED** (claim survives falsification attempts)

---

## 5. Negative Results (Preserved)

### 5.1 No Compression for Arbitrary SAT

**Hypothesis:** There exists a polynomial-time transformation that compresses arbitrary
3-SAT into bounded states.

**Result:** REFUTED (consistent with existing E03, E08, E10, E11 results).

**Evidence:**
- Random 3-SAT at ratio ≈ 4.26 has treewidth Ω(n)
- Bounded DP on random instances uses ~2^n states
- No compression mechanism found

### 5.2 No Spectral Compression

**Hypothesis:** Walsh-Hadamard or spectral representations can identify equivalent
partial configurations.

**Result:** NOT SUPPORTED (consistent with E03, E08).

**Evidence:**
- E03: Spectrally identical SAT/UNSAT pairs exist
- E08: Fourier sparsity ≈ 2^n on random instances

### 5.3 No Sub-Exponential Bound

**Hypothesis:** The 2^treewidth bound can be improved to sub-exponential in treewidth.

**Result:** OPEN (no evidence either way).

**Evidence:**
- No algorithm found with better than 2^tw bound
- No lower bound proof that 2^tw is optimal
- This would require breakthroughs in complexity theory

---

## 6. Falsification Summary

| Claim | Status | Falsification Attempts |
|-------|--------|------------------------|
| T4 does NOT achieve 2^tw | **CONFIRMED** | 3 attempts, all failed to disprove |
| Bounded DP achieves 2^tw | **CONFIRMED** | 3 attempts, all failed to disprove |
| Bounded DP is exact | **CONFIRMED** | 3 attempts, all failed to disprove |
| Primal tw is correct parameter | **CONFIRMED** | 2 attempts, all failed to disprove |
| Compression for arbitrary SAT | **REFUTED** | Consistent with existing negative results |
| Spectral compression | **NOT SUPPORTED** | Consistent with E03, E08 |
| Sub-exponential bound | **OPEN** | No evidence either way |

---

## 7. Honest Limitations

1. **Limited graph families tested.** We tested star, path, cycle, grid, dense, random,
   and structured families. There may be other families where the bounds behave differently.

2. **Small instance sizes.** Most tests used n ≤ 20 (brute force limit). Larger instances
   may reveal different behavior.

3. **Min-fill heuristic.** We used min-fill for elimination ordering. Other heuristics
   (min-degree, exact treewidth) might give different bounds.

4. **No formal proof of the 2^tw bound.** The bound is derived from properties of
   min-fill ordering and bucket elimination, but not formally verified in Lean.

5. **No lower bound.** We showed the bounded DP achieves 2^tw, but not that this is
   optimal (i.e., no algorithm can do better).
