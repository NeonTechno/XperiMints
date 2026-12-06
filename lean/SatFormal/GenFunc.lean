/-
SatFormal.GenFunc : the generating polynomial of a SAT instance.

Formalization C of the research programme.  For a formula `F` with `n` variables
define

  P_F(z) = Σ_{x : Assignment n} z ^ (energy x F)   ∈ ℕ[z].

Proved here:
  * the constant coefficient of `P_F` equals the number of satisfying assignments;
  * `F` is satisfiable iff the constant coefficient is positive.

Remark (not formalized here, verified numerically in Python): the coefficient of
z^j also admits a Möbius-inclusion–exclusion expression over clause subsets,
  N_j = Σ_{S ⊆ clauses} (−1)^{|S|−j} · C(|S|, j) · 2^{n − |V(S)|},
and a treewidth-DP computes all coefficients in time exponential in the frontier
width — matching the #P-hardness barrier.  See REPORT.md.
-/
import Mathlib
import SatFormal.Basic

namespace SatFormal

/-- The generating polynomial `P_F(z) = Σ_x z^{energy x F}` with coefficients in ℕ. -/
noncomputable def genPoly {n : ℕ} (F : Formula n) : Polynomial ℕ :=
  ∑ x : Assignment n, Polynomial.X ^ (energy x F)

/-- The number of satisfying assignments of `F`. -/
noncomputable def countSatisfying {n : ℕ} (F : Formula n) : ℕ :=
  ∑ x : Assignment n, if energy x F = 0 then 1 else 0

/-- The constant coefficient of `P_F` counts the satisfying assignments. -/
theorem coeff_zero_eq_countSatisfying {n : ℕ} (F : Formula n) :
    (genPoly F).coeff 0 = countSatisfying F := by
  simp only [genPoly, countSatisfying, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : energy x F = 0
  · subst h
    simp [Polynomial.coeff_X_pow]
  · rw [if_neg h, Polynomial.coeff_X_pow, if_neg (Ne.symm h)]

/-- `countSatisfying F` is the cardinality of the solution set. -/
theorem countSatisfying_eq_card {n : ℕ} (F : Formula n) :
    countSatisfying F =
      (Finset.univ.filter (fun x : Assignment n => energy x F = 0)).card := by
  rw [countSatisfying, ← Finset.card_eq_sum_ones]
  have hsub : Finset.univ.filter (fun x : Assignment n => energy x F = 0) ⊆ Finset.univ :=
    Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub (fun x _ hx => by
    rw [if_neg (fun hp => hx (Finset.mem_filter.mpr ⟨hp, Finset.mem_univ x⟩))])]
  rw [Finset.sum_congr rfl (fun x hx => by rw [if_pos (Finset.mem_filter.mp hx).1])]

theorem coeff_zero_eq_card {n : ℕ} (F : Formula n) :
    (genPoly F).coeff 0 =
      (Finset.univ.filter (fun x : Assignment n => energy x F = 0)).card :=
  (coeff_zero_eq_countSatisfying F).trans (countSatisfying_eq_card F)

/-- `F` is satisfiable iff the constant coefficient of `P_F` is positive. -/
theorem satisfiable_iff_coeff_zero_pos {n : ℕ} (F : Formula n) :
    satisfiable F ↔ 0 < (genPoly F).coeff 0 := by
  rw [coeff_zero_eq_card, Finset.card_pos]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (energy_zero_iff_sat x F).mpr hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (energy_zero_iff_sat x F).mp (Finset.mem_filter.mp hx).1⟩

end SatFormal
