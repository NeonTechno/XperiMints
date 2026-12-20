# E20 Next Directions

**Date:** 2025-12-20
**Purpose:** Recommended future work based on E20 findings.

---

## 1. High Priority: Lean Formalization of Bucket Elimination

### 1.1 The Gap

The current Lean `Treewidth.lean` formalizes an unmerged elimination DP with the SAME
overly conservative "live" definition as the Python T4. It does NOT achieve the 2^tw
bound. A new Lean module is needed to formalize bucket elimination properly.

### 1.2 Proposed Module: `BoundedDP.lean`

```lean
import Mathlib
import SatFormal.Basic

namespace SatFormal

/-- A factor is a mapping from assignments to a subset of variables to polynomials. -/
structure Factor (n : ℕ) where
  scope : Finset (Fin n)
  table : (Fin n → Bool) → Polynomial ℕ
  -- table depends only on scope: if x, y agree on scope, table x = table y

/-- Bucket elimination step: eliminate variable v from a set of factors. -/
def eliminateVariable {n : ℕ} (factors : List (Factor n)) (v : Fin n) : Factor n :=
  -- Multiply all factors involving v, sum over v's values
  -- Result is a factor over (union of scopes) \ {v}
  ...

/-- The bucket elimination algorithm computes genPoly. -/
theorem bucketElimination_eq_genPoly {n : ℕ} (F : Formula n) :
  bucketElimination F.clauses (minFillOrder (primalGraph F)) = genPoly F := by
  ...

/-- The state space at each step is bounded by 2^(treewidth+1). -/
theorem bucketElimination_state_bound {n : ℕ} (F : Formula n) :
  peakStates (bucketElimination F.clauses) ≤ 2 ^ (treewidthUpperBound F + 1) := by
  ...

end SatFormal
```

### 1.3 Proof Obligations

1. **Correctness:** Bucket elimination computes the same polynomial as the semantic
   definition (`genPoly`).
2. **State bound:** The maximum factor table size is ≤ 2^(tw+1).
3. **Termination:** The algorithm terminates for any elimination order.
4. **Edge cases:** Empty clauses, duplicate clauses, contradictory literals.

### 1.4 Connection to Existing Lean Code

- Reuse `Basic.lean` for SAT semantics
- Extend `Treewidth.lean` with the bucket elimination model
- Connect to `Mobius.lean` for the coefficient computation

---

## 2. Medium Priority: E19 Converse Direction

### 2.1 The Gap

E19 proves the forward direction (SAT ⇒ rank deficient) but the converse
(UNSAT ⇒ full rank) is only empirically verified (97/97).

### 2.2 Proposed Work

1. **Prove the converse mathematically:** Show that for shared-dummy encodings,
   any null vector must have the form y_v = (1−2x*_v)/3, y_dummy = 0.
2. **Formalize in Lean:** Add `GaugeRank.lean` with the forward direction proof
   and (if possible) the converse.
3. **Search for counterexamples:** Test whether the converse holds for all
   shared-dummy encodings or only specific subfamilies.

### 2.3 Mathematical Obstacle

The converse requires showing: if A·y = 0 for the signed incidence matrix A of a
shared-dummy encoding, then y must have the specific structure. This is a linear
algebra problem that may require characterizing the null space of A.

---

## 3. Medium Priority: Tighter Treewidth Bounds

### 3.1 The Gap

The min-fill heuristic gives an upper bound tw_ub on treewidth. The actual treewidth
may be smaller. Tighter bounds would improve the state space estimate.

### 3.2 Proposed Work

1. **Exact treewidth for small n:** Compute exact treewidth for n ≤ 20 using
   branch-and-bound or dynamic programming.
2. **Better heuristics:** Compare min-fill, min-degree, and other heuristics.
3. **Lower bounds:** Prove lower bounds on treewidth for specific families
   (e.g., expanders, grids).

---

## 4. Lower Priority: Research Directions from E20

### 4.1 Information-Theoretic Compression

**Question:** Can we prove lower bounds on the information required to represent
SAT instances?

**Approach:**
- Communication complexity lower bounds
- Circuit complexity lower bounds for #SAT
- Relationship to known results (e.g., #SAT requires exponential size circuits
  unless PH collapses)

### 4.2 Algebraic Compression

**Question:** Can P_F(z) be represented more compactly than the full polynomial?

**Approach:**
- Sparse polynomial representations
- Factored forms
- Arithmetic circuits with bounded fan-in
- Tensor network representations

### 4.3 AI-Discovered Invariants

**Question:** Can the discovery engine propose new invariants that enable compression?

**Approach:**
- Use `sat_research/discovery/` engine
- Propose candidate invariants
- Test with counterexample search
- Formalize promising candidates in Lean

### 4.4 Cross-Environmental Computation

**Question:** Do alternative representations (quantum-inspired, geometric, spectral)
provide compression?

**Approach:**
- Extend E14–E18 experiments
- Test on bounded-treewidth instances
- Compare with bounded DP baseline

---

## 5. Immediate Next Steps

1. **Create `BoundedDP.lean`:** Formalize bucket elimination in Lean with the 2^tw bound
2. **Update `LEAN_T3_T4.md`:** Document the discrepancy between Lean core and Python T4
3. **Update `STATUS.md`:** Correct the T4 complexity claim
4. **Run full E20 experiment:** Generate complete dataset (non-quick mode)
5. **Add E20 to experiment catalog:** Update `EXPERIMENT_CATALOG.md`

---

## 6. Long-Term Vision

The ultimate goal of the XperiMints research programme is to determine whether AI can
discover mathematical invariants or representations that make SAT solving tractable
for arbitrary instances. E20 has established:

1. **Bounded treewidth is the right structural parameter** for exact DP algorithms
2. **The original T4 implementation was incorrect** in its complexity claim
3. **A correct reference implementation exists** (bucket elimination)

The next phase should focus on:
- Formalizing the correct algorithm in Lean
- Exploring whether any structural conditions beyond bounded treewidth enable
  compression
- Maintaining rigorous distinction between proved theorems, experimental observations,
  and conjectures
