# Lean verification of T3 and the T4 elimination core

## Status

- **T3 is formalized and kernel-checked** in `lean/SatFormal/Mobius.lean`.
- **T4 has a proved elimination and frontier-independence core** in
  `lean/SatFormal/Treewidth.lean`. The concrete merged Python function
  `treewidth_dp_coeffs`, including its `satbits` representation and min-fill order, is
  **not** formally identified with that core. Its full soundness and runtime claim remain
  numerical/experimental.
- No `P = NP` or `P ≠ NP` claim is made.

## T3: exact coefficients by inclusion–exclusion

For a formula with clause list `cs` of length `m`, subsets are finsets of clause **indices**
`Fin m`, so duplicate clauses retain multiplicity. For `S : Finset (Fin m)`, let `L(S)` be
its selected literals and `V(S)` their variables. Define

```text
subsetG(S) = 2^(n - |V(S)|)   if no two literals in L(S) have the same variable
                                                   and opposite polarities
           = 0                otherwise.
```

The zero case is essential: a contradictory selected subset has no assignment that falsifies
all its literals. The proved integer identity is

```text
N_j = Σ_{S ⊆ Fin m} (-1)^(|S| + j) * C(|S|, j) * subsetG(S).
```

The sign `(-1)^(|S| + j)` is equivalent to `(-1)^(|S| - j)` on the nonzero terms and avoids
natural-number subtraction in the exponent.

The main Lean results are:

- `SatFormal.energyExactCount_eq_sum_subsetG`: the exact-`j` energy count has this subset sum.
- `SatFormal.coeff_genPoly_eq_energyExactCount`: that count is `(genPoly F).coeff j`.
- `SatFormal.commonBad_card_eq_subsetG`: the semantic common-violation count equals the
  consistency-qualified `subsetG` value.

The proof first establishes a general finite-set inclusion–exclusion theorem, then instantiates
it with clause indices. It does not identify clauses by value and therefore does not collapse
duplicates.

## T4: proved elimination core and frontier invariant

`SatFormal.Treewidth` defines a fuel-bounded, unmerged variable-elimination DP. Its semantics
are explicit: at a remaining-variable set `R`, the residual polynomial sums over completions
and counts violated clauses that still have a variable in `R`. Empty clauses are handled by a
separate constant offset.

Proved results include:

- `eliminationDP_eq_residual`: the DP equals its residual semantics for every fuel bound large
  enough for the remaining set.
- `eliminationDP_initial_eq_genPoly`: the initial DP value equals `genPoly F`, including formulas
  with empty clauses.
- `live`: processed variables that share a clause with at least one remaining variable.
- `eliminationDP_congr_live`: changing the assignment outside `live R` does not change the DP
  result. This is the key invariant required for sound frontier memoization.

These are real proofs about the stated Lean model. They are **not** a proof that the specific
Python dictionary/map implementation is definitionally or extensionally identical to it, nor a
formal proof of its `2^frontier` runtime bound.

## Python correction and numerical checks

An edge test found that the Python DP raised `ValueError` on empty clauses. `sat_research/genfunc.py`
now skips empty clauses during frontier construction and adds their constant violation count to
the final histogram. `tests/test_genfunc.py` covers empty, unit, duplicate, contradictory, and
repeated-variable clauses, plus randomized small edge instances.

Verification performed in this sandbox:

- `cd lean && lake build` — successful, including `SatFormal.Mobius` and `SatFormal.Treewidth`.
- `python -m unittest discover -s tests -v` — 12 tests passed.
- 84 randomized exact cross-checks passed for brute force, the Lean-style Möbius sum, and the
  corrected DP on `n = 0..6`, including empty, duplicate, and contradictory clauses.
- Grep audit of the new Lean modules found no `sorry`, `admit`, `axiom`, or `native_decide`.
- `#print axioms` on the four main theorems reports only the standard Lean logical axioms
  `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` is present.

## Remaining work

1. Define the concrete Python frontier state transition in Lean and prove its equivalence to the
   elimination core, including the `satbits` invariant and aggregation of equal keys.
2. Prove the runtime/state-count bound separately; exactness alone does not establish it.
3. Retain the distinction between experimental agreement and kernel-checked theorems in all
   reports and experimental ledgers.
