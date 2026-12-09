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
  (Finset.univ.filter (fun x : Assignment n => (0 : ℕ) = energy x F)).card

/-- The indicator sum equals the filtered cardinality. -/
theorem sum_energy_indicator {n : ℕ} (F : Formula n) :
    (∑ x : Assignment n, if (0 : ℕ) = energy x F then 1 else 0) = countSatisfying F := by
  classical
  have key : (∑ x ∈ Finset.univ.filter (fun x : Assignment n => (0 : ℕ) = energy x F),
      (fun x => if (0 : ℕ) = energy x F then 1 else 0) x)
        = (∑ x : Assignment n, (fun x => if (0 : ℕ) = energy x F then 1 else 0) x) :=
    Finset.sum_subset (Finset.filter_subset _ _)
      (fun x _ hx => by
        rw [if_neg (fun hp => hx
          (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp⟩))])
  rw [← key]
  show (∑ x ∈ Finset.univ.filter (fun x : Assignment n => (0 : ℕ) = energy x F),
      (fun x => if (0 : ℕ) = energy x F then 1 else 0) x) =
    (Finset.univ.filter (fun x : Assignment n => (0 : ℕ) = energy x F)).card
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl fun x hx => by
    dsimp only
    exact if_pos (Finset.mem_filter.mp hx).2

/-- The constant coefficient of `P_F` counts the satisfying assignments. -/
theorem coeff_zero_eq_countSatisfying {n : ℕ} (F : Formula n) :
    (genPoly F).coeff 0 = countSatisfying F := by
  classical
  simp only [genPoly, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
  exact sum_energy_indicator F

/-- `countSatisfying F` is the cardinality of the solution set (by definition). -/
theorem countSatisfying_eq_card {n : ℕ} (F : Formula n) :
    countSatisfying F =
      (Finset.univ.filter (fun x : Assignment n => (0 : ℕ) = energy x F)).card := rfl

theorem coeff_zero_eq_card {n : ℕ} (F : Formula n) :
    (genPoly F).coeff 0 =
      (Finset.univ.filter (fun x : Assignment n => (0 : ℕ) = energy x F)).card :=
  (coeff_zero_eq_countSatisfying F).trans (countSatisfying_eq_card F)

/-- `F` is satisfiable iff the constant coefficient of `P_F` is positive. -/
theorem satisfiable_iff_coeff_zero_pos {n : ℕ} (F : Formula n) :
    satisfiable F ↔ 0 < (genPoly F).coeff 0 := by
  rw [coeff_zero_eq_countSatisfying]
  show satisfiable F ↔ 0 < countSatisfying F
  unfold countSatisfying
  rw [Finset.card_pos]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    show y ∈ Finset.univ.filter (fun x : Assignment n => (0 : ℕ) = energy x F)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
      ((energy_zero_iff_sat y F).mpr hy).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (energy_zero_iff_sat y F).mp (Finset.mem_filter.mp hy).2.symm⟩

end SatFormal
