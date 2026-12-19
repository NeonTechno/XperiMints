# Research Status Table

Mandated summary of every major claim, its evidence class, formalization state, and current status.
All statuses are stated honestly: nothing here claims P = NP.

**Lean verification status: VERIFIED IN-SANDBOX.** The Lean 4.11.0 + Mathlib v4.11.0 toolchain
was installed and `cd lean && lake build` completes with **0 errors**: 8 modules, **66 theorems**,
0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`. See the verification section below and
`CROSS_ENVIRONMENTAL_COMPUTATION.md` (Part IX) for the full module table.

| Claim | Evidence | Formalized? | Status |
|---|---|---|---|
| Energy zero iff SAT (`min_x E_F(x) = 0 ⟺ F satisfiable`) | Mathematical proof | Yes | **Proven in Lean, build verified** (`lean/SatFormal/Basic.lean`: `energy_zero_iff_sat`, `minEnergy_zero_iff_satisfiable`). |
| Generating-function constant term counts SAT solutions (`[z⁰] P_F(z) = #SAT(F)`, satisfiable ⟺ constant coeff > 0) | Mathematical proof | Yes | **Proven in Lean, build verified** (`lean/SatFormal/GenFunc.lean`). |
| Output transformations preserve minimizers under conditions (shift, positive scaling, strictly monotone, increasing nonlinear; negative scaling/reflection swap min and max) | Mathematical proof | Yes | **Proven in Lean, build verified** (`lean/SatFormal/Transforms.lean`). Cross-checked numerically in E06 on 2,000 random vectors + all experiment instances. |
| Fourier representation: Walsh–Hadamard orthogonality/inversion/Parseval; sparsity instance-dependent | Experiments | Partially | Orthogonality and inversion **proven in Lean, build verified** (`lean/SatFormal/Fourier.lean`); Parseval verified exactly in E18 (error 0.0 after a normalization fix). Sparsity ≈ 2ⁿ on random instances (E08); **no compression mechanism that helps worst-case 3-SAT was found**. |
| Polynomial representation for arbitrary 3-SAT (the "effective dimension compression" T(F)) | Research | No | **Open.** Counterexamples documented: spectrally identical SAT/UNSAT gauge pairs (E03), expander-like incidence graphs defeating treewidth DP (E11), BDD width growing as 2^{n−w} (E10), #P-hardness barrier of P_F(z) (E07 + #SAT reduction), exponential-precision extraction barrier (E18). No construction meets all five compression requirements. |
| Polynomial quantum solution (BQP = NP via SAT encoding) | Research | No | **Open / not supported by any evidence found.** Exact Grover simulation gives the expected √N speedup only (E09); QAOA depth 1–2 with the **corrected, unitarity-verified standard mixer** shows no advantage on any family (E09/E16); bosonic/CV encodings require Θ(2^n) mean photon number or exponential precision (E09). Shift theorem (Exp 27A): output shift g = f + b changes no algorithmic complexity; **no BQP ⟹ P = NP inference is made.** |
| Alternative logical laws: Kleene 3-valued SAT ≡ Boolean SAT; Łukasiewicz fuzzy threshold semantics cannot distinguish SAT from UNSAT | Mathematical proof + experiments | Yes | **Proven in Lean, build verified** (`lean/SatFormal/AltLogic.lean`: `kleene_sat_iff`, `kleeneClauseValue_tt`, `lukasiewicz_threshold_trivial`, `lukasiewicz_accepts_unsatisfiable`); confirmed empirically in E14 (56/56 rows trivially accept; Kleene tracks Boolean exactly). New this session. |
| XOR gadget and one-auxiliary QUBO gadget correctness | Mathematical proof + experiments | Yes | **Proven in Lean, build verified** (`lean/SatFormal/Gadgets.lean`: `xor_gadget_satF`, `qubo_gadget`, `qubo_gadget_min`); Python encoders audited against the Lean gadget (correct). The first Lean draft encoded XNOR and was refuted by the kernel during verification — see `RESEARCH_LEDGER.md` items 6–8. |
| Geometric embeddings (isometric lift, projections, LP relaxation, navigation, sublevel-set topology) | Experiments | No | Isometric lift preserves all pairwise distances exactly (error 0.0) — carries the whole landscape, gains nothing; LP relaxation trivially feasible on 100% of rows; gradient-flow navigation fails on hard instances; Betti-0 recorded (E15). No geometric route to poly-time SAT. |
| Cross-environmental pipeline (same instance through 10 environments) | Experiments | No | E16: no environment beats the Boolean baseline without paying exponentially elsewhere (simulation memory, precision, or lost certification power). |
| Phase transitions under environmental change (density α, mixing μ; BP/decimation/WalkSAT) | Experiments | No | E17: smooth degradation; no regime flip where a losing representation becomes effective; no UNSAT certification. Empirical transitions only — explicitly not complexity-theoretic claims. |
| P = NP | Unresolved unless rigorously proven | No | **Open.** No polynomial-time algorithm for arbitrary 3-SAT was discovered. The conditional statement *3-SAT ∈ P ⟹ P = NP* is formalized in Lean (`lean/SatFormal/Reductions.lean`: `np_subset_P_of_3SAT_in_P`) under an explicit, clearly exposed Cook–Levin hypothesis; the open problem itself appears only as the `def ThreeSATInP`, never assumed. |
| Signed-incidence rank over ℝ separates SAT/UNSAT on shared-dummy encodings | Experiments (97/97 = 100%) | No | **New (E19).** For 3-CNF formulas encoding 2-variable constraints via the shared-dummy gadget, rank_ℝ(signed incidence matrix) = n iff SAT, = n+1 iff UNSAT. Verified on tseitin_gauge + equiv_chain (n=6–36). Null vector y_v=(1−2x*_v)/3, y_dummy=0 verified exactly. GF(2) rank does NOT separate. Does NOT generalize to random 3-SAT, xor_chain, pigeonhole, or mixed formulas. Restricted structural result — not a general 3-SAT algorithm. See `E19_RANK_SEPARATOR.md`. |

## Lean verification status (mandatory disclosure)

- **All eight Lean modules have been machine-checked in this sandbox**: Lean 4.11.0 + Mathlib
  v4.11.0 toolchain installed; `cd lean && lake build` → **Build completed successfully, 0
  errors**. 66 theorems across Basic, Transforms, GenFunc, GenFunc2, Fourier, Gadgets, AltLogic,
  Reductions.
- All Lean files contain **zero** `sorry`, `admit`, `axiom`, or `native_decide` (verified by
  `grep -rn "sorry\|admit\|^axiom\|native_decide" lean/` — the only matches are doc comments).
- Conditional assumptions are explicit: `np_subset_P_of_3SAT_in_P` takes the Cook–Levin reduction
  as a named hypothesis `h_cook_levin`; `InNP` is a deliberately opaque class that is never
  inhabited.
- During verification the Lean kernel **refuted the first draft of the XOR gadget** (it encoded
  XNOR, not XOR); the corrected gadget is proven in `Gadgets.lean` and the Python encoders were
  audited against it (they were already correct). Full record: `RESEARCH_LEDGER.md`.
- Re-verify locally with: `cd lean && lake exe cache get && lake build` (toolchain
  `leanprover/lean4:v4.11.0`, Mathlib `v4.11.0`).
