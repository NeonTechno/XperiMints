# Research Ledger — chronological record of discoveries, failures, and verifications

Newest entries last. Evidence classes: **[Lean]** machine-checked, **[Math]** argued, **[Exp]**
experimental, **[Bug]** defect found & fixed, **[Conj]** conjecture.

## Session 1 (prior work, audited in this session)

1. **[Exp]** Program established from an empty workspace: E01–E13, ground-truth discipline
   (Glucose3 + certificate + enumeration + Z3), instance families, Lean library skeleton.
2. **[Exp] E03**: spectrally matched SAT/UNSAT Tseitin gauge pairs — bit-identical primal and
   incidence spectra at every tested n ≤ 24. Negative result for unsigned-spectral approaches.
3. **[Exp] E07**: treewidth-DP coefficients of P_F exactly equal brute force; cost 2^{width}.
4. **[Lean]** Energy/SAT equivalence, [z⁰]P_F = #SAT, Walsh orthogonality/inversion, minimizer
   preservation suite, conditional P ⊇ NP statement (all later kernel-verified — see below).
5. **[Bug] F6**: DP frontier-guard soundness bug found and fixed by the DP/brute-force equality
   check (clauses never opened for m > n).

## Session 2 (this investigation — grand research mission)

6. **[Lean] Full build verification of the prior Lean library.** Lean 4.11.0 + Mathlib toolchain
   installed in the sandbox; `lake build` → 0 errors. Prior "UNVERIFIED-IN-SANDBOX" status
   upgraded to verified. 5 modules, 45 theorems at that point.
7. **[Bug] QAOA mixer verification path was broken** (`NameError` in
   `mixer_unitarity_check`): the check that was supposed to validate the mixer could not run.
   Fixed; 16/16 rows now pass (unitarity, tensor-product agreement, single-qubit rotation;
   all errors < 1e−12). The mixer is the mandated standard `exp(−iβ Σᵢ Xᵢ)`.
8. **[Lean + Bug] The kernel falsified the first draft of the XOR gadget.** `xorGadgetFormula` as
   drafted excluded (0,0,0) and admitted (1,1,1) — it encoded **XNOR**, not XOR; `decide` refuted
   the compiled iff goals. Root cause: literal polarities inverted. Corrected to
   `(x∨y∨¬z) ∧ (x∨¬y∨z) ∧ (¬x∨y∨z) ∧ (¬x∨¬y∨¬z)`; `xor_gadget_all` and `xor_gadget_satF` now
   machine-checked. **Audit consequence:** Python `instances.py:xor_clauses` checked against the
   corrected gadget — it was already correct, so E03/E11 conclusions stand.
9. **[Lean + Exp] Kleene 3-valued logic ≡ Boolean logic for SAT** (`kleene_sat_iff`,
   `kleeneClauseValue_tt`): a clause reaches Kleene-`tt` iff some literal is Boolean-determined
   true; satisfiability over {T,F,U} coincides with Boolean satisfiability. **Provable
   environment equivalence** — Experiment A's main positive result. Empirically mirrored in E14.
10. **[Lean + Exp] Łukasiewicz fuzzy threshold semantics is provably blind**
    (`lukasiewicz_threshold_trivial`, `lukasiewicz_accepts_unsatisfiable`): at the constant ½
    valuation every nonempty clause has value exactly ½ regardless of satisfiability; every
    threshold t ≤ ½ is met unconditionally; the concrete UNSAT formula x₀ ∧ ¬x₀ is accepted.
    E14 confirms on all 56 instance rows (sat_preserved = False across SAT and UNSAT alike).
    **Rigorous negative result** for the "multi-valued logic makes SAT easier" hypothesis.
11. **[Bug] `sat_research/pipeline.py` had two silent correctness bugs**: `ising_couplings`
    unpacked in the wrong order (so the "Ising" SA ran on a scrambled Hamiltonian) and the Ising
    decode had off-by-one variable keys (so verification would KeyError or mis-verify). Both
    fixed; pipeline round-trip (`decoded_verified` vs ground truth) now consistent.
12. **[Bug] Parseval measurement artifact**: `walsh_hadamard` uses the H/2ⁿ normalization, so the
    recorded Parseval "error" ≈ 1 − 2⁻ⁿ was a scaling artifact. Rescaled to the orthogonal
    convention inside `complex_func.walsh_parseval_check`: Parseval now exact (0.0) for f =
    1[E_F=0] and f = E_F. The identity was never false — the measurement was.
13. **[Bug] `alt_laws.evaluate_environment` referenced an undefined name** (`preserved`) in the
    Kleene branch — would have crashed E14. Fixed; the branch now reports the Lean-backed
    verdict.
14. **[Bug] `isometry_check` materialized N×N×n pairwise-distance tensors** (≈ 0.5 TB at n=16,
    OOM-killed the run). Rewritten to sampled pairs with exact Hamming distances
    (squared Euclidean distance in the cube = popcount(i⊕j)); now O(N·d) memory, error 0.0
    everywhere.
15. **[Exp] E14 (new)**: five alternative-law environments evaluated across 7 families ×
    4 sizes × 2 seeds. Quantified: reversible overhead 2.75×; probabilistic 7/8 guarantee holds
    on every instance; Łukasiewicz trivially accepts everything; Kleene tracks Boolean exactly.
16. **[Exp] E15 (new)**: geometry of the solution set and of formula-level invariants.
    Isometric lift = exact (error 0.0); LP relaxation trivially feasible on 100% of rows;
    gradient-flow navigation fails on hard instances; **21-feature poly-time classifier reaches
    85.7% held-out accuracy** on phase-transition instances but degrades toward the base rate on
    adversarial families (`equiv_chain_unsat`, `pigeonhole`, `xor_chain`). Betti-0 of
    {E_F ≤ 2} recorded (typically 1–2 components).
17. **[Exp] E16 (new)**: cross-environmental pipeline over 10 environments with
    transform-cost/solve-cost/verification accounting. Structure of the outcome: exact quantum
    simulations pay 2ⁿ memory; heuristics never certify UNSAT; Kleene reduces to Boolean by
    theorem; **no environment beats the Boolean baseline without paying exponentially elsewhere**.
18. **[Exp] E17 (new)**: BP + decimation + WalkSAT across density α and across mixed
    environments (μ-scan). Smooth degradation, no regime flip where a losing representation
    becomes effective; decimation never certifies UNSAT.
19. **[Exp] E18 (new)**: root-multiplicity identity P_F(z) = z^{E_min}Q(z), Q(0) = #argmin,
    verified on every instance; **multiplicity extraction from numerical evaluation requires
    exponentially small ε in E_min** — the precision counterpart of the Lean #P-hardness theorem
    for [z⁰]P_F. Zero-set preservation: shift/scale/square/log1p yes; exp/sigmoid no.
20. **[Lean] `AltLogic.lean` completed**: 14 theorems, 0 `sorry`; full project build
    **66 theorems, 0 errors, 0 axioms**.
21. **[Conj] New conjecture (C4)**: the held-out accuracy of any *poly-time formula invariant*
    classifier on phase-transition instances is bounded away from 100% by a constant gap; the
    E15 adversarial families are witnesses in the small. (Untested in general; see
    `NEXT_RESEARCH_DIRECTIONS.md`.)

## Session 3 (signed-gauge separator — Experiment I, Option A)

22. **[Exp] E19 — Signed-incidence rank over ℝ separates SAT from UNSAT on shared-dummy
    encodings (97/97 = 100%).** For 3-CNF formulas encoding 2-variable constraints
    (x_u = x_v or x_u ≠ x_v) via the shared-dummy gadget — each constraint a↔b compiled to
    (a∨b∨d), (a∨b∨¬d), (¬a∨¬b∨d), (¬a∨¬b∨¬d) with one shared dummy d — the rank over ℝ of
    the signed incidence matrix A satisfies: SAT ⇒ rank = n (deficient by 1 from n+1 columns),
    UNSAT ⇒ rank = n+1 (full column rank). Tested on tseitin_gauge (n=6–36, 8 seeds) and
    equiv_chain (n=6–18, 5 seeds): **97/97 pairs separated by rank over ℝ**. The GF(2) rank
    separates only 10/97 (10.3%) — the sign information lives only over ℝ. The null vector
    y_v = (1−2·x*_v)/3 (original vars), y_dummy = 0 is verified exactly (A·y = 0) in 97/97
    SAT cases. **Limitations**: does NOT generalize to random 3-SAT (all full rank), xor_chain
    (per-gate auxiliaries, not shared dummy — all full rank), pigeonhole (all full rank), or
    mixed formulas (shared-dummy + non-conforming clauses — deficiency becomes unreliable).
    Disconnected constraint graphs still work. This is a poly-time test (matrix rank) but
    applies only to the pure shared-dummy encoding family — a restricted structural result,
    not a general 3-SAT algorithm. Tseitin and equivalence-chain families are already known
    to be in P; the significance is the new linear-algebraic characterization, not a new
    algorithm for a hard problem.

## Failed hypotheses register (extended)

| # | Hypothesis | Verdict | Evidence |
|---|---|---|---|
| F8 | A third truth value (Kleene) can simplify SAT search | refuted — exact equivalence with Boolean SAT | `kleene_sat_iff` [Lean], E14 |
| F9 | Fuzzy/continuous truth values expose SAT structure via thresholds | refuted — threshold test is provably satisfiability-blind | `lukasiewicz_threshold_trivial`, `lukasiewicz_accepts_unsatisfiable` [Lean], E14 |
| F10 | Geometric navigation (gradient flow on the multilinear extension) reaches solutions | refuted on hard instances — local-minima obstruction | E15/E16 [Exp], consistent with E04 barriers |

## Verified findings register (new this session)

- Kleene ≡ Boolean for 3-SAT satisfiability [Lean].
- Łukasiewicz threshold semantics cannot distinguish SAT from UNSAT [Lean].
- XOR gadget (corrected) and 1-aux QUBO gadget exactness [Lean].
- Standard QAOA mixer implementation: unitary, matches tensor-product reference [Exp, 16/16].
- Isometric embeddings carry the full landscape; nothing is gained [Exp + Math argument].
- Parseval identity exact for indicator and energy spectra [Exp after Bug-fix #12].
- Root multiplicity of P_F at z=0 equals E_min; numerically readable only with exponentially
  small ε [Exp + Lean #P context].
- Cross-environmental accounting: no environment wins without paying elsewhere [Exp].

## Session 4 (Option C — Lean T3/T4)

23. **[Lean] T3 is proved** in `lean/SatFormal/Mobius.lean`: exact energy coefficients equal the
    consistency-qualified clause-index inclusion–exclusion sum, and `genPoly` coefficients equal
    those counts. Duplicate clauses retain multiplicity; contradictory subsets contribute zero.
24. **[Lean] T4 elimination core is proved** in `lean/SatFormal/Treewidth.lean`: the fuel-bounded
    unmerged DP equals `genPoly`, and `eliminationDP_congr_live` proves independence outside the
    live frontier. The concrete merged Python map and its runtime bound remain [Exp].
25. **[Bug] Empty-clause DP failure fixed**: `treewidth_dp_coeffs` now applies a constant violation
    offset instead of calling `min` on an empty position list. Regression tests are in
    `tests/test_genfunc.py`.
26. **[Exp] Verification**: `lake build` passes; all 12 Python unit tests pass; 84 randomized
    exact brute-force/Möbius/DP cross-checks pass on `n = 0..6` edge instances. See
    `LEAN_T3_T4.md`.
