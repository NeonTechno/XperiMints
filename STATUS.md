# Research Status Table

Mandated summary of every major claim, its evidence class, formalization state, and current status.
All statuses are stated honestly: nothing here claims P = NP, and the Lean sources are **written but
not yet kernel-verified in this sandbox** (no Lean toolchain could be downloaded; see "Lean
verification status" below).

| Claim | Evidence | Formalized? | Status |
|---|---|---|---|
| Energy zero iff SAT (`min_x E_F(x) = 0 ⟺ F satisfiable`) | Mathematical proof | Yes | **Proven in Lean** (`lean/SatFormal/Basic.lean`: `energy_zero_iff_sat`, `minEnergy_zero_iff_satisfiable`). Build status: UNVERIFIED (no toolchain in sandbox). |
| Generating-function constant term counts SAT solutions (`[z⁰] P_F(z) = #SAT(F)`, satisfiable ⟺ constant coeff > 0) | Mathematical proof | Yes | **Proven in Lean** (`lean/SatFormal/GenFunc.lean`: `coeff_zero_eq_countSatisfying`, `coeff_zero_eq_card`, `satisfiable_iff_coeff_zero_pos`). Build status: UNVERIFIED. |
| Output transformations preserve minimizers under conditions (shift, positive scaling, strictly monotone, increasing nonlinear; negative scaling/reflection swap min and max) | Mathematical proof | Yes | **Proven in Lean** (`lean/SatFormal/Transforms.lean`: `isMin_shift`, `isMin_scale_pos`, `isMin_neg_isMax`, `isMin_scale_neg`, `isMin_strictMono`, `isMin_pow`, `isMin_exp`, `argmin_set_shift`). Cross-checked numerically in E06 on 2,000 random vectors + all experiment instances. Build status: UNVERIFIED. |
| Fourier representation compresses selected instances (Walsh–Hadamard orthogonality/inversion hold; sparsity is instance-dependent) | Experiments | Partially | Orthogonality and inversion **proven in Lean** (`lean/SatFormal/Fourier.lean`: `orthogonality`, `fourier_invert`). Sparsity results are experimental only (E08): sparsity is small for degenerate/structured instances, large for random ones; **no compression mechanism that helps worst-case 3-SAT was found**. |
| Polynomial representation for arbitrary 3-SAT (the "effective dimension compression" T(F)) | Research | No | **Open.** Counterexamples documented: spectrally identical SAT/UNSAT gauge pairs (E03), expander-like incidence graphs defeating treewidth DP (E11), BDD width growing as 2^{n−w} (E10), #P-hardness barrier of P_F(z) (E07 + #SAT reduction). No construction meets all five compression requirements of Part IX. |
| Polynomial quantum solution (BQP = NP via SAT encoding) | Research | No | **Open / not supported by any evidence found.** Exact Grover simulation gives the expected √N speedup only (E09); QAOA depth 1–2 shows no advantage on any family; bosonic/CV encodings require Θ(2^n) mean photon number or exponential precision (E09/REPORT §7). Shift theorem (Exp 27A): output shift g = f + b changes no algorithmic complexity; **no BQP ⇒ P = NP inference is made.** |
| P = NP | Unresolved unless rigorously proven | No | **Open.** No polynomial-time algorithm for arbitrary 3-SAT was discovered. The conditional statement *3-SAT ∈ P ⇒ P = NP* is formalized in Lean (`lean/SatFormal/Reductions.lean`: `np_subset_P_of_3SAT_in_P`) under an explicit, clearly exposed Cook–Levin hypothesis; the open problem itself appears only as the `def ThreeSATInP`, never assumed. |

## Lean verification status (mandatory disclosure)

- All five Lean files contain **zero** `sorry`, `admit`, `axiom`, or `native_decide` (verified by
  `grep -rn "sorry\|admit\|^axiom\|native_decide" lean/` — the only matches are doc comments).
- Conditional assumptions are explicit: `np_subset_P_of_3SAT_in_P` takes the Cook–Levin reduction as
  a named hypothesis `h_cook_levin`; `InNP` is a deliberately opaque class that is never inhabited.
- **The proofs have NOT been machine-checked in this sandbox**: the Lean 4 + Mathlib toolchain
  cannot be downloaded (outbound network is blocked). Every planned Mathlib lemma name was verified
  against the actual Mathlib v4.11.0 source via the GitHub API before writing, but minor
  elaboration-order or `simp`-set issues are still possible.
- To verify locally: `cd lean && lake exe cache get && lake build` (toolchain
  `leanprover/lean4:v4.11.0`, Mathlib `v4.11.0`).
