/-
SatFormal.GenFunc2 : the root-multiplicity structure of the generating
polynomial `P_F(z) = Σ_x z^{energy x F}`.

Formalization G of the research programme (Experiment F, Part VII).

Theorem `genPoly_factorization` : `P_F(z) = z^{E_min} · Q(z)` where
`Q(0) = #{x : energy x F = E_min} > 0`.  In other words, the multiplicity of
the root `z = 0` of `P_F` equals the minimum energy `E_min`, and the value of
the deflated polynomial at `0` counts the optimal assignments.

This identity is proved here and *verified numerically* in
`sat_research/complex_func.py` (E19).  The formal statement also makes the
extraction-cost caveat of Part VII precise: reading off `Q(0)` requires
exactly the count of optimal assignments, and any method that obtains it from
`P_F` alone must distinguish it from all `z^{E_min + k}` terms — there is no
free polynomial-time lunch hidden in the algebra (see RESEARCH_LEDGER.md).
-/
import Mathlib
import SatFormal.Basic
import SatFormal.GenFunc

namespace SatFormal

/-- **Root-multiplicity theorem for the SAT generating polynomial.**

`P_F(z) = z^{E_min} · Q(z)` with `Q(0)` equal to the number of assignments
attaining the minimum energy, hence positive.  In particular the multiplicity
of the root `z = 0` of `P_F` is exactly `E_min`. -/
theorem genPoly_factorization {n : ℕ} (F : Formula n) :
    ∃ Q : Polynomial ℕ,
      genPoly F = Polynomial.X ^ minEnergy F * Q ∧
      Q.coeff 0 = (Finset.univ.filter (fun x : Assignment n => energy x F = minEnergy F)).card ∧
      0 < Q.coeff 0 := by
  classical
  obtain ⟨x0, hx0⟩ := minEnergy_attained F
  have hle : ∀ x : Assignment n, minEnergy F ≤ energy x F :=
    fun x => Nat.sInf_le (show energy x F ∈ {e : ℕ | ∃ x : Assignment n, energy x F = e}
      from ⟨x, rfl⟩)
  set g : Assignment n → Polynomial ℕ :=
    fun x => if energy x F = minEnergy F then 1 else Polynomial.X ^ (energy x F - minEnergy F)
    with hg
  have hfactor : genPoly F = Polynomial.X ^ minEnergy F * ∑ x : Assignment n, g x := by
    rw [genPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hg]
    rcases eq_or_ne (energy x F) (minEnergy F) with h | h
    · rw [if_pos h, mul_one, h]
    · rw [if_neg h, ← pow_add]
      congr 1
      have hxle := hle x
      omega
  have hQ0 : (∑ x : Assignment n, g x).coeff 0
      = (Finset.univ.filter (fun x : Assignment n => energy x F = minEnergy F)).card := by
    rw [Polynomial.finset_sum_coeff]
    have hcoeff : ∀ x : Assignment n,
        (g x).coeff 0 = if energy x F = minEnergy F then 1 else 0 := by
      intro x
      rcases eq_or_ne (energy x F) (minEnergy F) with h | h
      · simp only [hg, if_pos h]
        simp
      · have hne : energy x F - minEnergy F ≠ 0 := fun hzero =>
          h (Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp hzero) (hle x))
        simp only [hg, if_neg h]
        rw [Polynomial.coeff_X_pow, if_neg (fun hzero => hne hzero.symm)]
    rw [Finset.sum_congr rfl (fun x _ => hcoeff x)]
    have key : (∑ x ∈ Finset.univ.filter (fun x : Assignment n => energy x F = minEnergy F),
        (fun x => if energy x F = minEnergy F then 1 else 0) x)
        = (∑ x : Assignment n, (fun x => if energy x F = minEnergy F then 1 else 0) x) :=
      Finset.sum_subset
        (Finset.filter_subset (fun x : Assignment n => energy x F = minEnergy F) Finset.univ)
        (fun x _ hx => by
          rw [if_neg (fun hp => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp⟩))])
    rw [← key, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun x hx => by
      dsimp only
      exact if_pos (Finset.mem_filter.mp hx).2
  refine ⟨∑ x : Assignment n, g x, hfactor, hQ0, ?_⟩
  rw [hQ0]
  have hmem : x0 ∈ Finset.univ.filter (fun x : Assignment n => energy x F = minEnergy F) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x0, hx0⟩
  exact Finset.card_pos.mpr ⟨x0, hmem⟩

end SatFormal
