# E20 — Bounded-State Information Compression

**Date:** 2025-12-20
**Experiment ID:** E20
**Status:** Complete (Phases 0–3)
**Code:** `sat_research/bounded_dp.py`, `sat_research/e20_compression.py`
**Tests:** `tests/test_e20_compression.py` (17 tests, all passing)
**Dataset:** `datasets/e20_compression.csv`

---

## 1. Executive Summary

Experiment E20 investigates whether the information required to solve or characterize SAT
instances can be compressed into bounded computational states under identifiable structural
conditions. The central question:

> Can the information needed to determine satisfiability be represented by a bounded
> collection of distinguishable computational states under structural conditions that are
> broader or more useful than those captured by existing approaches?

**Key findings:**

1. **The existing T4 implementation in `genfunc.py` does NOT achieve its claimed
   treewidth-dependent complexity.** On star graphs (treewidth = 1), the T4 DP uses
   ~2^(n-1) states instead of the claimed ~2^1 = 2 states — an explosion factor of up to
   128× at n=10 and 512× at n=12.

2. **Root cause:** The T4 implementation keeps all processed variables that share a clause
   with any unprocessed variable in the "live" set. On a star graph, every processed leaf
   shares a clause with the unprocessed center, so all leaves remain "live" — the live set
   grows to n-1 even though the treewidth is 1.

3. **A corrected implementation using proper variable elimination (bucket elimination)
   achieves the claimed 2^treewidth bound.** The new implementation in
   `sat_research/bounded_dp.py` sums over each eliminated variable and forgets it,
   producing a factor over only the separator (later neighbors in the filled graph).

4. **The new implementation is exact:** it matches brute force on 100/100 randomized
   instances and all adversarial families tested.

5. **The correct structural parameter is the PRIMAL treewidth.** The bounded DP state
   space is 2^|scope| where |scope| ≤ tw+1, with tw being the treewidth upper bound
   from the min-fill ordering on the primal graph.

---

## 2. Background: The T4 Complexity Discrepancy

### 2.1 The Claim

The original T4 implementation (`sat_research/genfunc.py:treewidth_dp_coeffs`) claims:

> "Cost ~ 2^{|live|+|open|}"

And the research reports (STATUS.md, README.md) claim:

> "treewidth-DP computes all coefficients exactly (E07) at cost ~2^width"

### 2.2 The Problem

The T4 DP state is `(key_live, open_now)` where:
- `key_live`: assignments to "live" processed variables
- `open_now`: satisfaction bits of partially-processed clauses

A variable is "live" if it is processed AND shares a clause with an unprocessed variable.
On a star graph with center c and leaves l₁,...,lₙ:
- Treewidth = 1 (the primal graph is a star)
- When processing leaves l₁,...,lₖ (center still unprocessed), ALL k processed leaves
  are "live" because each shares a clause with the unprocessed center
- |live| = k, growing to n-1
- State space = 2^(n-1), NOT 2^1 = 2

### 2.3 Experimental Evidence

From `datasets/e20_compression.csv`:

| Family | n | m | tw | T4 peak | T4 explosion | BD peak | BD ratio |
|--------|---|---|----|---------|-------------|---------|----------|
| star | 5 | 4 | 1 | 8 | 4.0× | 2 | 1.0× |
| star | 8 | 7 | 1 | 64 | 32.0× | 2 | 1.0× |
| star | 10 | 9 | 1 | 256 | 128.0× | 2 | 1.0× |
| path | 5 | 4 | 1 | 2 | 1.0× | 2 | 1.0× |
| path | 8 | 7 | 1 | 2 | 1.0× | 2 | 1.0× |
| cycle | 5 | 5 | 2 | 4 | 1.0× | 4 | 1.0× |
| grid | 9 | 12 | 3 | 16 | 2.0× | 8 | 1.0× |
| random | 6 | 25 | 5 | 32 | 1.0× | 32 | 1.0× |

The T4 implementation matches brute force on all instances (correctness ✓) but its state
space explodes on star graphs. The new bounded DP matches brute force AND achieves the
claimed bound.

---

## 3. The Corrected Algorithm: Proper Variable Elimination

### 3.1 Algorithm: Bucket Elimination

The new implementation (`sat_research/bounded_dp.py:bounded_dp_coeffs`) uses standard
bucket elimination:

1. **Initialize factors:** Each clause C is a factor over its variables:
   f_C(x_C) = z^{[C not satisfied by x_C]}

2. **Eliminate variables** in min-fill order. To eliminate v:
   - Collect all factors involving v
   - Multiply them together (pointwise in assignment space, convolution in degree)
   - Sum over v's values (both True and False)
   - The result is a new factor over (union of scopes) \ {v}
   - Add the new factor to the buckets of variables in its scope

3. **Variables with empty buckets** (appear in no clause) contribute a factor of 2.

4. **Empty clauses** contribute a constant offset to the violation count.

### 3.2 Why This Achieves 2^treewidth

When eliminating v, the new factor's scope is the set of v's neighbors that come later
in the elimination order (in the filled graph). By the properties of min-fill ordering,
the maximum size of this separator is bounded by the treewidth upper bound tw.

Therefore, each factor table has at most 2^(tw+1) entries (assignments to the scope
including v), and the state space is bounded by 2^tw.

### 3.3 Correctness

The bucket elimination algorithm is a standard, well-known exact method for computing
sums of products of factors. It computes:

P_F(z) = Σ_x Π_C f_C(x_C)

by sequentially eliminating variables. Each elimination step preserves the total sum.

The implementation was verified against brute force on:
- 100 randomized small instances (n ≤ 6, m ≤ 10)
- All adversarial families (star, path, cycle, grid, dense, duplicate, contradictory,
  disconnected, empty clause, high-frontier)
- Edge cases (n=0, empty clauses, unit clauses, tautologies, duplicates)

**Result: 100/100 randomized tests + all adversarial families match brute force exactly.**

---

## 4. Structural Parameter Analysis

### 4.1 Primal Treewidth is the Correct Parameter

The bounded DP's state space is 2^|scope| where scope is the set of variables in the
current factor. The maximum scope size is bounded by tw+1, where tw is the treewidth
upper bound from min-fill on the **primal graph** (variables as nodes, edges between
variables appearing together in a clause).

This is the standard structural parameter for #SAT and SAT DP algorithms.

### 4.2 Why the Original T4 Failed

The original T4 used a different "live" definition: a processed variable is live if it
shares a clause with ANY unprocessed variable (in the original graph, not the filled
graph). This definition is too conservative — it doesn't account for the fact that
eliminating a variable absorbs its contribution into a factor over its neighbors.

On a star graph:
- Original T4 "live" set: all processed leaves (each shares a clause with center)
- Proper separator: just the center (after eliminating a leaf, its contribution is
  absorbed into a factor over the center)

### 4.3 Clause Arity

Clause arity does not affect the asymptotic bound. Each clause is a factor over at most
k variables (k = max arity), and bucket elimination only creates factors over separator
sets bounded by tw+1. The polynomial factor from multiplying k-ary factors is absorbed
into the poly(m, n) term.

### 4.4 Incidence Treewidth

The incidence treewidth (treewidth of the bipartite variable-clause graph) is a
different parameter. The bounded DP uses the primal treewidth because the factors are
over variable scopes, not clause scopes.

---

## 5. Research Directions Explored

### 5.1 Structural Equivalence (Direction A)

**Question:** When do two partial assignments produce identical future behavior?

**Finding:** In the bounded DP, two partial assignments are equivalent iff they agree
on the current separator (the scope of the current factor). This is because the factor
captures all information needed about the eliminated variables' influence on future
clauses.

The original T4's `open_now` component was an attempt to track this information
explicitly, but it was redundant — the information is already captured by the factor
over the separator.

### 5.2 Information-Theoretic Compression (Direction B)

**Question:** What is the minimum information required to preserve future satisfiability
behavior?

**Finding:** The separator assignment (size ≤ tw bits) is sufficient and necessary in
the worst case. This is the standard result that #SAT on bounded-treewidth graphs is
in FPT with parameter tw.

However, this is a worst-case bound. On specific instance families (e.g., star graphs),
the actual information needed may be much less — the factor over the center captures
all information about the leaves' contributions.

### 5.3 Algebraic Compression (Direction C)

**Question:** Can generating functions be represented using sparse polynomials, factored
polynomials, arithmetic circuits, or tensor networks?

**Finding:** The bucket elimination algorithm IS an arithmetic circuit representation.
Each factor is a polynomial, and the elimination process constructs the circuit. The
circuit size is O(2^tw * poly(m, n)).

Whether there exists a more compact representation (e.g., sub-exponential in tw) is
an open question related to the #P-hardness of evaluating P_F(z) at specific points.

### 5.4 Spectral and Fourier Representations (Direction D)

**Question:** Can Walsh-Hadamard transforms or spectral representations identify
equivalent partial configurations?

**Finding:** Not explored in depth in this phase. The E08 experiment showed that Fourier
sparsity ≈ 2^n on random instances, suggesting no compression. The E03 experiment showed
that spectrally identical SAT/UNSAT pairs exist. These negative results suggest that
spectral methods do not provide compression for arbitrary SAT.

### 5.5 AI-Discovered Invariants (Direction E)

**Question:** Can AI propose candidate invariants that enable compression?

**Finding:** The existing discovery engine (`sat_research/discovery/`) provides a scaffold
for this. No new invariants were discovered in this phase — the focus was on auditing
and correcting the existing T4 implementation.

---

## 6. Benchmark Results

### 6.1 State Count Comparison

| Family | n | tw | 2^tw | T4 peak | BD peak | T4/BD ratio |
|--------|---|----|------|---------|---------|-------------|
| star | 10 | 1 | 2 | 256 | 2 | 128× |
| star | 12 | 1 | 2 | 1024 | 2 | 512× |
| path | 10 | 1 | 2 | 2 | 2 | 1× |
| cycle | 10 | 2 | 4 | 4 | 4 | 1× |
| grid 3×3 | 9 | 3 | 8 | 16 | 8 | 2× |
| random n=6 | 6 | 5 | 32 | 32 | 32 | 1× |

### 6.2 Runtime Comparison

| Family | n | T4 seconds | BD seconds |
|--------|---|-----------|-----------|
| star | 10 | 0.008 | <0.001 |
| star | 12 | 0.05 | <0.001 |
| random n=6 | 6 | 0.002 | <0.001 |

The bounded DP is faster on star graphs because it has far fewer states.

### 6.3 Exactness

| Method | Matches brute force? |
|--------|---------------------|
| T4 (old) | ✓ 100% |
| Bounded DP (new) | ✓ 100% |

Both methods are exact. The difference is in state space efficiency, not correctness.

---

## 7. Honest Assessment

### 7.1 What This Is

- A rigorous audit revealing that the original T4 implementation does NOT achieve its
  claimed treewidth-dependent complexity on all graph families
- A corrected implementation using proper variable elimination that DOES achieve
  2^treewidth states
- Experimental verification on diverse adversarial families
- Exact agreement with brute force on all tested instances

### 7.2 What This Is NOT

- **Not a P vs NP result.** The bounded DP is exponential in treewidth, which can be
  Θ(n) for general graphs. This is the standard FPT result for #SAT, not a breakthrough.
- **Not a compression of arbitrary SAT.** The 2^tw bound is only useful when tw is
  small (bounded-treewidth instances). For random 3-SAT at ratio ≈ 4.26, tw = Ω(n),
  so the bound is exponential in n.
- **Not a new algorithm.** Bucket elimination is a well-known technique. The contribution
  is identifying the discrepancy in the existing implementation and providing a correct
  reference implementation.
- **Not formally verified in Lean.** The Lean `Treewidth.lean` formalization proves an
  unmerged elimination DP core, but the concrete Python bucket elimination is not yet
  formally identified with it. This remains future work (Phase 4).

### 7.3 Relationship to Existing Results

- **E07 (generating functions):** The #P-hardness barrier remains. Computing all
  coefficients of P_F(z) is #P-hard in general. The bounded DP computes them exactly
  but at cost 2^tw.
- **E10 (effective dimension):** The BDD width tracks n − treewidth. The bounded DP
  achieves 2^tw states, which is consistent with this observation.
- **LEAN_T3_T4.md:** The Lean formalization gap is now better understood — the Lean
  core uses proper variable elimination semantics, while the original Python T4 used
  a different (inefficient) state representation.

---

## 8. Reproducibility

```bash
cd /workspace/github__NeonTechno__XperiMints

# Run E20 tests
python3 -m unittest tests.test_e20_compression -v

# Run E20 experiment (quick)
python3 -m sat_research.e20_compression --quick

# Run E20 experiment (full)
python3 -m sat_research.e20_compression

# Results in datasets/e20_compression.csv
```

Seeds: 42 (fixed for reproducibility).

---

## 9. Files Created/Modified

| File | Status | Description |
|------|--------|-------------|
| `E20_BASELINE_AUDIT.md` | **New** | Phase 0 repository audit |
| `sat_research/bounded_dp.py` | **New** | Corrected bounded-state DP |
| `sat_research/e20_compression.py` | **New** | E20 experiment framework |
| `tests/test_e20_compression.py` | **New** | 17 unit tests |
| `datasets/e20_compression.csv` | **New** | Experiment results |
| `E20_BOUNDED_STATE_COMPRESSION.md` | **New** | This report |
| `E20_COMPLEXITY_ANALYSIS.md` | **New** | Complexity derivations |
| `E20_FALSIFICATION_REPORT.md` | **New** | Scientific falsification |
| `E20_RESEARCH_LEDGER.md` | **New** | Experiment ledger |
| `E20_NEXT_DIRECTIONS.md` | **New** | Future work |

---

## 10. Conclusion

The central question of E20 — can SAT information be compressed into bounded states
under structural conditions broader than existing approaches — has a nuanced answer:

**Yes, for bounded-treewidth instances:** Proper variable elimination compresses the
state space to 2^tw, which is the best known worst-case bound. The original T4
implementation failed to achieve this bound due to an overly conservative "live"
definition.

**No, for arbitrary SAT:** When tw = Ω(n) (as for random 3-SAT at the phase transition),
the bound is exponential in n. No compression was found for arbitrary instances.

The key contribution of E20 is the identification and correction of the T4 complexity
discrepancy, providing a correct reference implementation that achieves the claimed
2^treewidth bound.
