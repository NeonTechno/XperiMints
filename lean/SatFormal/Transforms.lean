/-
SatFormal.Transforms : Functional transformations and minimizer preservation.

Formalization B of the research programme:
  * shifting (`f ↦ f + c`) preserves minimizers;
  * positive scaling preserves minimizers;
  * negative scaling / reflection swaps minimizers and maximizers;
  * strictly monotone output maps (including `E ↦ E^k`, `k ≠ 0`, and `exp` on ℝ)
    preserve minimizers;
  * strictly monotone `φ` with `φ 0 = 0` preserves the zero pattern
    (hence satisfiability readings of transformed energies).

These results show that output transformations do not change the
computational content of the optimization problem.
-/
import Mathlib

namespace SatFormal

section Transforms

variable {α : Type*}

/-- `a` is a minimizer of `f`. -/
def IsMin {ι : Type*} [LinearOrder ι] (f : α → ι) (a : α) : Prop := ∀ b, f a ≤ f b

/-- `a` is a maximizer of `f`. -/
def IsMax {ι : Type*} [LinearOrder ι] (f : α → ι) (a : α) : Prop := ∀ b, f b ≤ f a

theorem isMin_of_pointwise_iff {ι : Type*} [LinearOrder ι] {f g : α → ι} {a : α}
    (h : ∀ x y : α, f x ≤ f y ↔ g x ≤ g y) : IsMin f a ↔ IsMin g a := by
  constructor <;> intro hm b
  · exact (h a b).mp (hm b)
  · exact (h a b).mpr (hm b)

theorem isMax_of_pointwise_iff {ι : Type*} [LinearOrder ι] {f g : α → ι} {a : α}
    (h : ∀ x y : α, f x ≤ f y ↔ g x ≤ g y) : IsMax f a ↔ IsMax g a := by
  constructor <;> intro hm b
  · exact (h b a).mp (hm b)
  · exact (h b a).mpr (hm b)

/-! ## Shifting (Experiment 27A) -/

/-- Shifting the output by a constant preserves minimizers exactly. -/
theorem isMin_shift (f : α → ℤ) (a : α) (c : ℤ) :
    IsMin f a ↔ IsMin (fun x => f x + c) a := by
  apply isMin_of_pointwise_iff
  intro x y
  show f x ≤ f y ↔ f x + c ≤ f y + c
  exact (add_le_add_iff_right c).symm

/-- The set of minimizers is invariant under output shifts. -/
theorem argmin_set_shift (f : α → ℤ) (c : ℤ) :
    {a | IsMin (fun x => f x + c) a} = {a | IsMin f a} := by
  ext a
  simp only [Set.mem_setOf_eq]
  exact (isMin_shift f a c).symm

/-! ## Scaling -/

/-- Positive scaling preserves minimizers. -/
theorem isMin_scale_pos (f : α → ℤ) (a : α) {k : ℤ} (hk : 0 < k) :
    IsMin f a ↔ IsMin (fun x => k * f x) a := by
  apply isMin_of_pointwise_iff
  intro x y
  constructor
  · intro h
    exact mul_le_mul_of_nonneg_left h hk.le
  · intro h
    by_contra hle
    push_neg at hle
    exact absurd (mul_lt_mul_of_pos_left hle hk) (not_lt.mpr h)

/-- Reflection (`f ↦ -f`) swaps minimizers and maximizers. -/
theorem isMin_neg_isMax (f : α → ℤ) (a : α) : IsMin f a ↔ IsMax (fun x => -f x) a := by
  constructor
  · intro hm b
    show -f b ≤ -f a
    exact neg_le_neg (hm b)
  · intro hm b
    have h := neg_le_neg (hm b)
    simpa using h

/-- Negative scaling swaps minimizers and maximizers. -/
theorem isMin_scale_neg (f : α → ℤ) (a : α) {k : ℤ} (hk : k < 0) :
    IsMin f a ↔ IsMax (fun x => k * f x) a := by
  have h1 : IsMin f a ↔ IsMin (fun x => (-k) * f x) a := isMin_scale_pos f a (by linarith)
  have h2 : IsMin (fun x => (-k) * f x) a ↔ IsMax (fun x => -((-k) * f x)) a :=
    isMin_neg_isMax _ a
  have h3 : (fun x => k * f x) = (fun x => -((-k) * f x)) := by
    funext x
    rw [neg_mul, neg_neg]
  rw [h3]
  exact h1.trans h2

/-- Affine output maps `f ↦ k * f + c` with `k > 0` preserve minimizers. -/
theorem isMin_affine (f : α → ℤ) (a : α) {k : ℤ} (hk : 0 < k) (c : ℤ) :
    IsMin f a ↔ IsMin (fun x => k * f x + c) a := by
  rw [isMin_scale_pos f a hk]
  exact isMin_shift (fun x => k * f x) a c

/-! ## Strictly monotone output transformations -/

/-- A strictly monotone output map preserves minimizers. -/
theorem isMin_strictMono {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    (f : α → ι) (a : α) (φ : ι → κ) (hφ : StrictMono φ) :
    IsMin f a ↔ IsMin (fun x => φ (f x)) a := by
  constructor <;> intro hm b
  · exact (hφ.le_iff_le).mpr (hm b)
  · exact (hφ.le_iff_le).mp (hm b)

/-- Nonlinear power maps `E ↦ E^k`, `k ≠ 0`, preserve minimizers. -/
theorem isMin_pow (E : α → ℕ) (a : α) {k : ℕ} (hk : k ≠ 0) :
    IsMin E a ↔ IsMin (fun x => E x ^ k) a := by
  apply isMin_of_pointwise_iff
  intro x y
  exact (Nat.pow_le_pow_iff_left hk).symm

/-- The real exponential is a strictly monotone output map. -/
theorem isMin_exp (f : α → ℝ) (a : α) :
    IsMin f a ↔ IsMin (fun x => Real.exp (f x)) a :=
  isMin_strictMono f a Real.exp Real.exp_strictMono

/-! ## Zero patterns -/

/-- A strictly monotone map fixing `0` preserves the zero pattern. -/
theorem zero_pattern_strictMono {ι : Type*} [LinearOrder ι] [Zero ι] (φ : ι → ι)
    (hφ : StrictMono φ) (h0 : φ 0 = 0) (u : ι) : u = 0 ↔ φ u = 0 := by
  constructor
  · intro h
    rw [h, h0]
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : φ u < φ 0 := hφ hlt
      rw [h0, h] at h1
      exact absurd h1 (lt_irrefl _)
    · have h1 : φ 0 < φ u := hφ hlt
      rw [h0, h] at h1
      exact absurd h1 (lt_irrefl _)

end Transforms

end SatFormal
