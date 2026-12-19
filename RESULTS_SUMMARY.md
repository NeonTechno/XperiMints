# Results Summary — strongest positive and negative results

Confidence labels: **verified** = machine-checked or independently reproduced; **experimental** =
reproducible experiment, no proof; **conditional** = proved under an explicitly exposed hypothesis.

## Strongest positive results

| # | Result | Class | Where |
|---|--------|-------|-------|
| P1 | **Kleene strong 3-valued satisfiability is exactly Boolean satisfiability** (`kleene_sat_iff`, `kleeneClauseValue_tt`). A clause reaches Kleene-`tt` iff some literal is Boolean-determined true. | verified [Lean] | `lean/SatFormal/AltLogic.lean`; E14 |
| P2 | **Łukasiewicz fuzzy threshold semantics provably cannot decide 3-SAT**: at the constant ½ valuation every nonempty clause has value exactly ½, so every threshold t ≤ ½ is met unconditionally — including on a *proved* UNSAT witness (x₀ ∧ ¬x₀). | verified [Lean] + [Exp] 56/56 rows | `lean/SatFormal/AltLogic.lean`; `datasets/e14_alt_laws.csv` |
| P3 | **Verified gadget library**: the standard 4-clause XOR gadget `x⊕y=z` (after the kernel caught and we fixed an XNOR polarity error in the first draft) and the exact one-auxiliary QUBO gadget `x₁x₂x₃ = min_y[y² + y(x₁−x₂−x₃) + x₂x₃]`. | verified [Lean] + [Exp] deviation 0.0 | `lean/SatFormal/Gadgets.lean`; `datasets/e12_verification.csv` |
| P4 | **Correct, unitarity-verified standard QAOA mixer** `U_B(β) = exp(−iβ Σᵢ Xᵢ)`: 16/16 verification rows pass (unitarity, pointwise tensor-product agreement, single-qubit rotation reference; all < 1e−12). | verified [Exp] | `sat_research/quantum.py`; `datasets/e14_alt_laws.csv` |
| P5 | **Full Lean build verified in-sandbox**, including `SatFormal.Mobius` and `SatFormal.Treewidth`; new modules contain no `sorry`/`admit`/`axiom`. | verified | `cd lean && lake build`; `LEAN_T3_T4.md` |
| P6 | **Cross-environmental accounting** (E16): the same instances through 10 environments with transform/solve/verification costs recorded; verification always against the original formula. | experimental | `datasets/e16_pipeline.csv` |
| P7 | **Poly-time invariant classifier**: 21 formula features → 85.7% held-out SAT/UNSAT accuracy on phase-transition instances (train 100%). | experimental | `datasets/e15_embeddings.csv` |
| P8 | **Root-multiplicity identity** P_F(z) = z^{E_min}Q(z), Q(0) = #argmin, holds on every tested instance; Parseval identity exact (error 0.0) after normalization fix. | experimental (identity elementary; Lean covers the constant-term side) | `datasets/e18_complex_func.csv` |
| P9 | Prior-session results preserved and re-verified: [z⁰]P_F = #SAT; energy zero ⟺ SAT; minimizer preservation suite; spectrally matched SAT/UNSAT pairs; exact treewidth-DP coefficients. | verified [Lean] / experimental | `lean/SatFormal/*`; E01–E13 |
| P10 | **Signed-incidence rank over ℝ separates SAT from UNSAT 97/97 (100%)** on shared-dummy 2-CNF-to-3-CNF encodings (tseitin_gauge + equiv_chain, n=6–36). Null vector y_v=(1−2x*_v)/3, y_dummy=0 verified exactly in all SAT cases. GF(2) rank does NOT separate (10/97). Does NOT generalize to random 3-SAT, xor_chain, pigeonhole, or mixed formulas. | experimental (97/97, robust) | `datasets/e19_gauge_rank.csv`; `E19_RANK_SEPARATOR.md` |
| P11 | **T3 Möbius coefficients and the T4 elimination/frontier core are Lean-proved**. T3 includes contradictory and duplicate clauses; T4 proves an unmerged elimination DP and live-frontier independence. The concrete merged Python map remains experimental. | verified [Lean] + [Exp] for Python map | `lean/SatFormal/Mobius.lean`; `lean/SatFormal/Treewidth.lean`; `LEAN_T3_T4.md` |

## Strongest negative results (limitations established)

| # | Result | Class | Where |
|---|--------|-------|-------|
| N1 | **Fuzzy/continuum-valued logic destroys the SAT distinction it was meant to expose** (see P2 — the negative-image of a positive theorem). | verified [Lean] | AltLogic.lean |
| N2 | **A third truth value adds no decision power** (see P1). | verified [Lean] | AltLogic.lean |
| N3 | **Isometric embeddings cannot help**: the orthonormal lift [x, 1−x]/√2 preserves all pairwise distances exactly (error 0.0), hence the entire landscape — no geometric mobility beyond the combinatorial. Random low-d projections only distort. | experimental + mathematical argument | `datasets/e15_embeddings.csv` |
| N4 | **LP relaxation triviality**: the all-½ point is feasible for every clause; the naive relaxation carries zero information (100% of rows). | experimental | `datasets/e15_embeddings.csv` |
| N5 | **Geometric navigation fails**: gradient flow from 8 starts rounds to non-solutions on hard instances; consistent with exact barrier measurements (E04). | experimental | `datasets/e15_{embeddings,pipeline}.csv` |
| N6 | **Generating-function extraction barrier**: reading E_min from numerically evaluated P_F(ε) requires ε shrinking exponentially in E_min; with [z⁰]P_F = #SAT [Lean], any exact evaluation of P_F is #P-hard. | experimental + verified | `datasets/e18_complex_func.csv`; `lean/SatFormal/GenFunc.lean` |
| N7 | **Quantum media give no poly advantage**: Grover √N only; QAOA p=1 (standard mixer) ≤ matched SA on every family; CTQW/adiabatic simulations cost 2^{Ω(n)} classically and certify nothing; CV encodings need 2^{Ω(n)} photon number or precision. | experimental | `datasets/e09_quantum.csv`, `e16_pipeline.csv` |
| N8 | **No regime flip**: across density α and environment-mixing μ, no representation that performs poorly in one regime becomes effective in another; BP/decimation/WalkSAT never certify UNSAT. | experimental | `datasets/e17_phases.csv` |
| N9 | **Reversible computation = classical power** at measured 2.75× gate overhead; no advantage. | experimental | `datasets/e14_alt_laws.csv` |
| N10 | **Invariant classifiers are heuristics**: the 85.7% classifier degrades toward base rate on constructed families (equivalence chains, pigeonhole, XOR chains) — by design of those families. | experimental | `datasets/e15_embeddings.csv` (`by_family`) |

## Performance comparison (headline numbers, full run unless noted)

| Method | Instance class | Result | Cost paid elsewhere |
|---|---|---|---|
| Glucose3 + certificate | all | exact decision, poly in practice | none (baseline) |
| Enumeration | n ≤ 22 | exact | 2ⁿ time |
| Grover (exact sim) | n ≤ 12 | √N queries (e.g. success 0.997 at optimal iters) | 2ⁿ simulation memory |
| QAOA p=1, standard mixer | n ≤ 12 | approx ratio ≈ 0.61, never beats SA | 2ⁿ simulation; grid search |
| CTQW | n ≤ 10 | modest best success; no certification | O(2^{3n}) diagonalization |
| SA / WalkSAT / decimation | all | fast on easy SAT; no UNSAT certificate | certification power |
| Gradient flow | n ≤ 12 | 0/8 starts on hard instances | completeness |
| Invariant classifier | n ≤ 12 | 85.7% held-out random; fails by construction on adversarial families | adversarial robustness |
| Treewidth DP on P_F | n ≤ 20 | exact all coefficients | 2^{frontier width} |
| CV/bosonic readout | analytic | needs 2^{Ω(n)} photons or precision | resource barrier |

## Confidence and limitations

- All quantum results are exact classical simulations on this throttled sandbox; hardware claims
  are out of scope and are not made.
- Small-n experiments (n ≤ 24) support the recorded limitation *statements* only at those sizes;
  asymptotic claims are made only where a theorem (Lean or classical) backs them.
- The invariant classifier's 85.7% is a point estimate over 42 held-out instances; the reported
  adversarial families are constructed, not sampled.
- The P-vs-NP question is untouched by every result above; the only complexity statement
  formalized is the *conditional* one (`3-SAT ∈ P ⟹ P = NP` under an explicit Cook–Levin
  hypothesis, never assumed true).
