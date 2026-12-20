# E20 Research Ledger

**Date:** 2025-12-20
**Purpose:** Chronological record of E20 experiment activities and findings.

---

## Session 1: E20 Initialization (2025-12-20)

### Phase 0: Repository Reconnaissance

**Actions:**
- Inspected complete repository structure (16 Python modules, 10 Lean modules, 19 experiments)
- Read all key source files: `genfunc.py`, `geometry.py`, `instances.py`, `gauge_rank.py`
- Read all Lean formalization: `Basic.lean`, `Mobius.lean`, `Treewidth.lean`, etc.
- Ran baseline tests: 12 Python tests passed, Lean build succeeded (66 theorems)
- Created `E20_BASELINE_AUDIT.md`

**Findings:**
- Repository is in good shape: all tests pass, Lean builds cleanly
- T4 implementation in `genfunc.py` has a complex state representation
- Lean `Treewidth.lean` proves an unmerged elimination DP core
- E19 rank separator works 97/97 on shared-dummy encodings

**Issues identified:**
- T4 complexity claim (~2^treewidth) needs audit
- Python T4 not formally identified with Lean core
- E19 converse direction not proved

### Phase 1: T4 Complexity Audit

**Actions:**
- Analyzed `treewidth_dp_coeffs` state representation in detail
- Wrote analysis scripts to measure live set sizes and open clause counts
- Tested adversarial graph families: star, path, cycle, grid, dense, disconnected
- Measured actual peak states vs claimed 2^treewidth bound

**Key discovery:**
On star graphs (treewidth = 1), the T4 DP uses ~2^(n-1) states instead of 2^1 = 2:

| n | treewidth | T4 peak | Explosion |
|---|-----------|---------|-----------|
| 5 | 1 | 8 | 4× |
| 10 | 1 | 256 | 128× |
| 20 | 1 | 262144 | 131072× |

**Root cause identified:**
The `live_after` function marks a processed variable as live if it shares ANY clause
with ANY unprocessed variable. On a star graph, every processed leaf shares a clause
with the unprocessed center, so all leaves remain "live" — the live set grows to n-1.

**Additional finding:**
The `open_now` component (satisfaction bits of open clauses) is redundant — it is
determined by the live variable assignments. However, this redundancy doesn't cause
the explosion; the `key_live` component alone is sufficient to cause it.

### Phase 2: Bounded DP Implementation

**Actions:**
- Designed corrected algorithm using proper variable elimination (bucket elimination)
- Implemented `sat_research/bounded_dp.py`
- Tested against brute force on 100+ instances
- Verified exactness and 2^treewidth bound

**Implementation details:**
- Each clause is a factor over its variables
- Variables eliminated in min-fill order
- When eliminating v: multiply all factors involving v, sum over v's values
- New factor over separator (later neighbors in filled graph)
- Variables with empty buckets contribute factor of 2
- Empty clauses handled as constant offset

**Bugs found and fixed during implementation:**
1. Factors not removed from all buckets when consumed → fixed by tracking factor IDs
2. Set modified during iteration → fixed by copying set before iteration
3. Variables with empty buckets not handled → fixed by multiplying by 2

**Verification results:**
- 100/100 randomized tests match brute force
- All adversarial families match brute force
- Peak states ≤ 2^(tw+1) on all families
- Star n=10: bounded DP peak=2 (vs T4 peak=256)

### Phase 3: E20 Experiment Framework

**Actions:**
- Created `sat_research/e20_compression.py` with adversarial instance generators
- Created `tests/test_e20_compression.py` (17 tests)
- Generated `datasets/e20_compression.csv` (27 rows)
- All 17 E20 tests pass

**Test coverage:**
- Exactness: star, path, cycle, grid, dense, duplicate, contradictory, disconnected,
  empty clause, high-frontier, random, edge cases
- Efficiency: star graphs achieve 2^tw bound, T4 explosion documented
- Decision version: bounded_dp_sat agrees with brute force

### Phase 11: Documentation

**Actions:**
- Created `E20_BOUNDED_STATE_COMPRESSION.md` (main report)
- Created `E20_COMPLEXITY_ANALYSIS.md` (complexity derivations)
- Created `E20_FALSIFICATION_REPORT.md` (scientific falsification)
- Created `E20_RESEARCH_LEDGER.md` (this file)
- Created `E20_NEXT_DIRECTIONS.md` (future work)

---

## Key Findings Summary

### Finding 1: T4 Complexity Claim is Incorrect

**Claim:** T4 achieves ~2^treewidth states.
**Reality:** T4 achieves ~2^(max live set size), which can be Θ(n) even for
treewidth-1 graphs (star graphs).

**Evidence:** Star n=20: T4 uses 262,144 states at treewidth 1 (131,072× over bound).

### Finding 2: Bounded DP Achieves 2^treewidth

**Claim:** Proper variable elimination (bucket elimination) achieves ~2^treewidth.
**Reality:** Confirmed on all tested families. Peak states ≤ 2^(tw+1).

**Evidence:** Star n=10: bounded DP uses 2 states at treewidth 1 (1.0× bound).

### Finding 3: Both Implementations Are Exact

**Claim:** Both T4 and bounded DP compute correct coefficients.
**Reality:** Confirmed. Both match brute force on all tested instances.

**Evidence:** 100/100 randomized tests + all adversarial families match.

### Finding 4: Lean Formalization Has Same Issue

**Claim:** Lean `Treewidth.lean` formalizes the efficient 2^tw algorithm.
**Reality:** Lean formalizes an unmerged elimination DP with the SAME overly
conservative "live" definition as Python T4. It does NOT achieve 2^tw.

**Evidence:** Lean `live` definition matches Python `live_after` definition.
Memoization by `live R` would still give 2^(n-1) states on star graphs.

### Finding 5: Primal Treewidth is the Correct Parameter

**Claim:** The correct structural parameter is primal treewidth.
**Reality:** Confirmed. State space = 2^|scope| where scope ⊆ variables,
|scope| ≤ primal_tw + 1.

**Evidence:** Clause arity contributes only polynomial factors; incidence treewidth
is not used.

---

## Bugs Discovered and Fixed

| # | Bug | Location | Impact | Status |
|---|-----|----------|--------|--------|
| B1 | T4 "live" definition too conservative | `genfunc.py:live_after` | State explosion on star graphs | Documented, not fixed (preserved for comparison) |
| B2 | Factors not removed from all buckets | `bounded_dp.py` (initial) | Incorrect results | **Fixed** |
| B3 | Set modified during iteration | `bounded_dp.py` (initial) | Runtime error | **Fixed** |
| B4 | Variables with empty buckets not handled | `bounded_dp.py` (initial) | Missing factor of 2 | **Fixed** |

---

## Test Results

### Python Tests

| Test Suite | Tests | Passed | Failed |
|------------|-------|--------|--------|
| Original tests | 12 | 12 | 0 |
| E20 tests | 17 | 17 | 0 |
| **Total** | **29** | **29** | **0** |

### Lean Build

| Metric | Value |
|--------|-------|
| Modules | 10 |
| Theorems | 66 |
| Errors | 0 |
| sorry/admit/axiom | 0 |
| Status | **Build successful** |

### E20 Experiment

| Metric | Value |
|--------|-------|
| Instances tested | 27 (quick mode) |
| T4 explosions >2× | 4 (all star graphs) |
| Bounded DP explosions >2× | 0 |
| Bounded DP mismatches | 0 |
| T4 mismatches | 0 |

---

## Reproducibility

```bash
cd /workspace/github__NeonTechno__XperiMints

# Install dependencies
pip install numpy scipy networkx pandas python-sat z3-solver

# Run all tests
python3 -m unittest discover -s tests -v

# Build Lean
cd lean && lake build

# Run E20 experiment
cd .. && python3 -m sat_research.e20_compression --quick

# Results
cat datasets/e20_compression.csv
```

Seed: 42 (fixed for reproducibility).
