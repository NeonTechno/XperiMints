/-
SatFormal.Fourier : the Walsh–Hadamard basis on the Boolean cube.

Formalization D of the research programme.  For `x : Fin n → Bool` and
`S : Finset (Fin n)` define the character

  χ_S(x) = ∏_{i ∈ S} (if x i then -1 else 1).

Proved here:
  * orthogonality of characters under the full-cube sum,
      Σ_x χ_S(x) χ_T(x) = 2^n if S = T, else 0;
  * the dual orthogonality over subsets,
      Σ_S χ_S(y) χ_S(x) = 2^n if y = x pointwise, else 0;
  * Fourier inversion over ℚ:  g(x) = Σ_S ĝ(S) χ_S(x)  with
      ĝ(S) = 2^{-n} Σ_y g(y) χ_S(y).

All proofs are complete (pairing/involution arguments); no `sorry`, no axioms.
-/
import Mathlib

namespace SatFormal.Fourier

abbrev Assignment (n : ℕ) := Fin n → Bool

/-- The Walsh–Hadamard character `χ_S(x) = ∏_{i ∈ S} (if x i then -1 else 1)`. -/
def chi {n : ℕ} (S : Finset (Fin n)) (x : Assignment n) : ℤ :=
  ∏ i ∈ S, if x i then (-1 : ℤ) else 1

/-! ## Basic character lemmas -/

theorem chi_self_mul {n : ℕ} (S : Finset (Fin n)) (x : Assignment n) :
    chi S x * chi S x = 1 := by
  rw [chi, chi, ← Finset.prod_mul_distrib]
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_const_one)
  cases x i <;> simp

theorem chi_eq_one {n : ℕ} {d : Assignment n} (hd : ∀ i, d i = false) (S : Finset (Fin n)) :
    chi S d = 1 := by
  rw [chi]
  refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_const_one)
  rw [hd i]

/-- Removing a member `j` of `S` multiplies the character by `±1`. -/
theorem chi_erase_of_mem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S)
    (d : Assignment n) :
    chi (S.erase j) d = (if d j then (-1 : ℤ) else 1) * chi S d := by
  have h1 : chi S d = (if d j then (-1 : ℤ) else 1) * chi (S.erase j) d := by
    rw [chi, chi, ← Finset.mul_prod_erase S _ hj]
  rw [h1, mul_assoc]
  have hsq : (if d j then (-1 : ℤ) else 1) * (if d j then (-1 : ℤ) else 1) = 1 := by
    cases d j <;> simp
  rw [hsq, one_mul]

/-- Adding a non-member `j` multiplies the character by `±1`. -/
theorem chi_insert_of_not_mem {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    (d : Assignment n) :
    chi (insert j S) d = (if d j then (-1 : ℤ) else 1) * chi S d := by
  rw [chi, chi, Finset.prod_insert hj]

/-- Characters multiply pointwise: `χ_S(y) χ_S(x) = χ_S(y ⊕ x)`. -/
theorem chi_mul_chi {n : ℕ} (S : Finset (Fin n)) (y x : Assignment n) :
    chi S y * chi S x = chi S (fun i => y i != x i) := by
  rw [chi, chi, chi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases y i <;> cases x i <;> simp

/-! ## Orthogonality over subsets -/

/-- Flip membership of `j` in `S`. -/
def flipMem {n : ℕ} (j : Fin n) (S : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ S then S.erase j else insert j S

theorem flipMem_involutive {n : ℕ} {j : Fin n} (S : Finset (Fin n)) :
    flipMem j (flipMem j S) = S := by
  by_cases hjS : j ∈ S
  · have e1 : flipMem j S = S.erase j := if_pos hjS
    rw [e1]
    have e2 : flipMem j (S.erase j) = insert j (S.erase j) :=
      if_neg (by simp : j ∉ S.erase j)
    rw [e2, Finset.insert_erase hjS]
  · have e1 : flipMem j S = insert j S := if_neg hjS
    rw [e1]
    have e2 : flipMem j (insert j S) = S.erase j (insert j S) :=
      if_pos (Finset.mem_insert_self j S)
    rw [e2, Finset.erase_insert hjS]

theorem flipMem_ne {n : ℕ} {j : Fin n} (S : Finset (Fin n)) : flipMem j S ≠ S := by
  intro h
  by_cases hjS : j ∈ S
  · have h1 : S.erase j = S := by
      have e1 : flipMem j S = S.erase j := if_pos hjS
      rw [e1]
      exact h
    exact (by simp : j ∉ S.erase j) (by rw [h1]; exact hjS)
  · have h1 : insert j S = S := by
      have e1 : flipMem j S = insert j S := if_neg hjS
      rw [e1]
      exact h
    exact hjS (by rw [← h1]; exact Finset.mem_insert_self j S)

theorem chi_flipMem {n : ℕ} {d : Assignment n} {j : Fin n} (hdj : d j = true)
    (S : Finset (Fin n)) : chi (flipMem j S) d = -chi S d := by
  by_cases hjS : j ∈ S
  · have e1 : flipMem j S = S.erase j := if_pos hjS
    rw [e1, chi_erase_of_mem hjS, hdj]
    simp
  · have e1 : flipMem j S = insert j S := if_neg hjS
    rw [e1, chi_insert_of_not_mem hjS, hdj]
    simp

/-- If some bit of `d` is `true`, the characters sum to zero over all subsets. -/
theorem sum_chi_zero_of_ne_zero {n : ℕ} {d : Assignment n} (hd : ∃ i, d i = true) :
    ∑ S : Finset (Fin n), chi S d = 0 := by
  obtain ⟨j, hj⟩ := hd
  exact Finset.sum_ninvolution (flipMem j)
    (fun S => by rw [chi_flipMem hj S]; ring)
    (fun S _ => flipMem_ne S) (fun _ => Finset.mem_univ _) flipMem_involutive

/-- If all bits of `d` are `false`, the characters sum to `2^n`. -/
theorem sum_chi_eq_two_pow {n : ℕ} {d : Assignment n} (hd : ∀ i, d i = false) :
    ∑ S : Finset (Fin n), chi S d = 2 ^ n := by
  have h1 : ∀ S : Finset (Fin n), chi S d = 1 := fun S => chi_eq_one hd S
  rw [Finset.sum_congr rfl (fun S _ => h1 S)]
  simp [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow]

/-! ## Orthogonality over the cube -/

/-- Updating the assignment at `j` negates the character when `j ∈ S`. -/
theorem chi_update_neg {n : ℕ} (S : Finset (Fin n)) (x : Assignment n) {j : Fin n}
    (hj : j ∈ S) : chi S (Function.update x j (!x j)) = -chi S x := by
  rw [chi, ← Finset.mul_prod_erase S _ hj, Function.update_same, chi,
    ← Finset.mul_prod_erase S _ hj]
  have hErase : ∏ i ∈ S.erase j, (if (Function.update x j (!x j)) i then (-1 : ℤ) else 1)
      = ∏ i ∈ S.erase j, (if x i then (-1 : ℤ) else 1) :=
    Finset.prod_congr rfl (fun i hi => by
      rw [Function.update_noteq (Finset.ne_of_mem_erase hi)])
  rw [hErase]
  cases x j <;> simp

/-- Updating the assignment outside `S` leaves the character unchanged. -/
theorem chi_update_unchanged {n : ℕ} (S : Finset (Fin n)) (x : Assignment n) {j : Fin n}
    (hj : j ∉ S) (b : Bool) : chi S (Function.update x j b) = chi S x := by
  have hP : ∏ i ∈ S, (if (Function.update x j b) i then (-1 : ℤ) else 1)
      = ∏ i ∈ S, (if x i then (-1 : ℤ) else 1) :=
    Finset.prod_congr rfl (fun i hi => by
      rw [Function.update_noteq (fun h => hj (h ▸ hi))])
  rw [chi, chi, hP]

private theorem eq_of_sd_empty {α : Type*} [DecidableEq α] {S T : Finset α}
    (h : S Δ T = ∅) : S = T := by
  apply Finset.ext
  intro i
  have h1 : i ∈ S → i ∈ T := by
    intro hi
    by_contra h2
    have h3 : i ∈ S Δ T := by
      simp only [Finset.mem_sd]
      exact Or.inl ⟨hi, h2⟩
    rw [h] at h3
    exact Finset.not_mem_empty i h3
  have h2 : i ∈ T → i ∈ S := by
    intro hi
    by_contra h3
    have h4 : i ∈ S Δ T := by
      simp only [Finset.mem_sd]
      exact Or.inr ⟨hi, h3⟩
    rw [h] at h4
    exact Finset.not_mem_empty i h4
  exact ⟨h1, h2⟩

private theorem update_update_same {α : Sort*} {β : α → Sort*} [DecidableEq α]
    (f : ∀ a, β a) (a : α) (v w : β a) :
    Function.update (Function.update f a v) a w = Function.update f a w := by
  funext b
  by_cases h : b = a
  · subst h
    simp [Function.update_same]
  · simp [Function.update_noteq h]

/-- **Orthogonality of the Walsh–Hadamard basis.**
    `Σ_x χ_S(x) χ_T(x) = 2^n` if `S = T`, and `0` otherwise. -/
theorem orthogonality {n : ℕ} (S T : Finset (Fin n)) :
    (∑ x : Assignment n, chi S x * chi T x) = if S = T then 2 ^ n else 0 := by
  by_cases hST : S = T
  · subst hST
    rw [if_pos rfl]
    have h1 : ∀ x : Assignment n, chi S x * chi S x = 1 := fun x => chi_self_mul S x
    rw [Finset.sum_congr rfl (fun x _ => h1 x)]
    simp [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool,
      Fintype.card_fin]
  · rw [if_neg hST]
    have hsd : S Δ T ≠ ∅ := fun h => hST (eq_of_sd_empty h)
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hsd
    have hg1 : ∀ x : Assignment n,
        chi S x * chi T x
          + chi S (Function.update x j (!x j)) * chi T (Function.update x j (!x j)) = 0 := by
      intro x
      rcases Finset.mem_sd.mp hj with ⟨hjS, hjT⟩ | ⟨hjT, hjS⟩
      · rw [chi_update_neg S x hjS, chi_update_unchanged T x hjT]
        ring
      · rw [chi_update_neg T x hjS, chi_update_unchanged S x hjT]
        ring
    have hg2 : ∀ x : Assignment n, Function.update x j (!x j) ≠ x := by
      intro x h
      have h1 := congrFun h j
      rw [Function.update_same] at h1
      cases x j <;> simp at h1
    have hg3 : ∀ x : Assignment n,
        Function.update (Function.update x j (!x j)) j
            (!Function.update x j (!x j) j) = x := by
      intro x
      rw [Function.update_same, Bool.not_not, update_update_same, Function.update_eq_self]
    exact Finset.sum_ninvolution (fun x => Function.update x j (!x j)) hg1
      (fun x _ => hg2 x) (fun _ => Finset.mem_univ _) hg3

/-! ## Fourier inversion -/

/-- The Fourier coefficient `ĝ(S) = 2^{-n} Σ_y g(y) χ_S(y)`, over ℚ. -/
def what {n : ℕ} (g : Assignment n → ℤ) (S : Finset (Fin n)) : ℚ :=
  ((2 ^ n : ℕ) : ℚ)⁻¹ * ∑ y : Assignment n, (g y : ℚ) * (chi S y : ℚ)

/-- **Fourier inversion**: `g(x) = Σ_S ĝ(S) χ_S(x)` for every `g : cube → ℤ`. -/
theorem fourier_invert {n : ℕ} (g : Assignment n → ℤ) (x : Assignment n) :
    (g x : ℚ) = ∑ S : Finset (Fin n), what g S * (chi S x : ℚ) := by
  have inner : ∀ y : Assignment n,
      (∑ S : Finset (Fin n), ((chi S y : ℚ) * (chi S x : ℚ)))
        = if (∀ i, y i = x i) then ((2 ^ n : ℕ) : ℚ) else 0 := by
    intro y
    by_cases hEq : ∀ i, y i = x i
    · rw [if_pos hEq]
      have hd : ∀ i, (y i != x i) = false := by
        intro i
        rw [hEq i]
        simp
      have h3 : ∀ S : Finset (Fin n),
          ((chi S y : ℚ) * (chi S x : ℚ)) = ((chi S (fun i => y i != x i) : ℤ) : ℚ) := by
        intro S
        exact_mod_cast chi_mul_chi S y x
      have h2 : ∀ S : Finset (Fin n), ((chi S y : ℚ) * (chi S x : ℚ)) = (1 : ℚ) := by
        intro S
        rw [h3 S, chi_eq_one hd]
        simp
      rw [Finset.sum_congr rfl (fun S _ => h2 S)]
      simp [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow]
    · rw [if_neg hEq]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hEq
      have hdj : (fun i => y i != x i) j = true := by
        cases y j <;> cases x j <;> simp_all
      have h3 : ∀ S : Finset (Fin n),
          ((chi S y : ℚ) * (chi S x : ℚ)) = ((chi S (fun i => y i != x i) : ℤ) : ℚ) := by
        intro S
        exact_mod_cast chi_mul_chi S y x
      have h2 : ∑ S : Finset (Fin n), ((chi S y : ℚ) * (chi S x : ℚ)) = 0 := by
        rw [Finset.sum_congr rfl (fun S _ => h3 S)]
        exact_mod_cast sum_chi_zero_of_ne_zero ⟨j, hdj⟩
      rw [h2, mul_zero]
  have expand : (∑ S : Finset (Fin n), what g S * (chi S x : ℚ))
      = ((2 ^ n : ℕ) : ℚ)⁻¹ *
        ∑ y : Assignment n, (g y : ℚ) *
          (∑ S : Finset (Fin n), ((chi S y : ℚ) * (chi S x : ℚ))) := by
    calc (∑ S : Finset (Fin n), what g S * (chi S x : ℚ))
        = ∑ S : Finset (Fin n), (((2 ^ n : ℕ) : ℚ)⁻¹ *
              ∑ y : Assignment n, (g y : ℚ) * (chi S y : ℚ)) * (chi S x : ℚ) := rfl
      _ = ((2 ^ n : ℕ) : ℚ)⁻¹ * ∑ S : Finset (Fin n),
            (∑ y : Assignment n, (g y : ℚ) * (chi S y : ℚ)) * (chi S x : ℚ) := by
          congr 1
          exact Finset.sum_congr rfl (fun S _ => by rw [mul_assoc])
      _ = ((2 ^ n : ℕ) : ℚ)⁻¹ * ∑ S : Finset (Fin n),
            ∑ y : Assignment n, ((g y : ℚ) * (chi S y : ℚ)) * (chi S x : ℚ) := by
          congr 1
          exact Finset.sum_congr rfl (fun S _ => by rw [Finset.sum_mul])
      _ = ((2 ^ n : ℕ) : ℚ)⁻¹ * ∑ y : Assignment n, (g y : ℚ) *
            ∑ S : Finset (Fin n), ((chi S y : ℚ) * (chi S x : ℚ)) := by
          rw [Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl (fun y _ => by
            rw [Finset.sum_congr rfl (fun S _ => by rw [mul_assoc]), ← Finset.mul_sum])
  rw [expand, Finset.sum_eq_single x
    (fun y _ hy => by rw [inner y, if_neg (fun hAll => hy (funext hAll)), mul_zero])
    (fun h => absurd (Finset.mem_univ x) h),
    if_pos (fun _ => rfl), mul_comm (g x : ℚ) ((2 ^ n : ℕ) : ℚ), ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]

end SatFormal.Fourier
