import Mathlib
import SatFormal.Basic
import SatFormal.GenFunc

namespace SatFormal

namespace Mobius

open Finset

def A (t j : ℕ) : ℤ :=
  ∑ k ∈ range (t + 1), ((-1 : ℤ) ^ (k + j)) * ((t.choose k * k.choose j : ℕ) : ℤ)

lemma A_eq (t j : ℕ) : A t j = if t = j then 1 else 0 := by
  classical
  by_cases hj : j ≤ t
  · have hjt1 : j ≤ t + 1 := Nat.le_succ_of_le hj
    let f : ℕ → ℤ := fun k =>
      ((-1 : ℤ) ^ (k + j)) * ((t.choose k * k.choose j : ℕ) : ℤ)
    have hf_zero : ∑ k ∈ range j, f k = 0 := by
      apply sum_eq_zero
      intro k hk
      have hkj : k < j := mem_range.mp hk
      dsimp [f]
      rw [Nat.choose_eq_zero_of_lt hkj]
      simp
    have hsplit := sum_range_add_sum_Ico f hjt1
    have hA : A t j = ∑ k ∈ Ico j (t + 1), f k := by
      dsimp [A]
      change (∑ k ∈ range (t + 1), f k) = _
      rw [← hsplit, hf_zero, zero_add]
    rw [hA, sum_Ico_eq_sum_range]
    have hterm : ∀ r ∈ range (t + 1 - j), f (j + r) =
        ((-1 : ℤ) ^ r) * (t.choose j : ℤ) * (((t - j).choose r : ℕ) : ℤ) := by
      intro r hr
      have hrlt : r < t + 1 - j := mem_range.mp hr
      have hsum : j + r ≤ t := by omega
      have hjr : j ≤ j + r := Nat.le_add_right j r
      have hsub : j + r - j = r := by omega
      have hsign : (-1 : ℤ) ^ ((j + r) + j) = (-1 : ℤ) ^ r := by
        rw [show (j + r) + j = r + 2 * j by omega, pow_add, pow_mul]
        simp
      dsimp [f]
      rw [Nat.choose_mul hsum hjr, hsub, hsign, Nat.cast_mul]
      ring
    have hrewrite : (∑ r ∈ range (t + 1 - j), f (j + r)) =
        ∑ r ∈ range (t + 1 - j),
          ((-1 : ℤ) ^ r) * (t.choose j : ℤ) * (((t - j).choose r : ℕ) : ℤ) :=
      sum_congr rfl hterm
    rw [hrewrite]
    have hfactor : (∑ r ∈ range (t + 1 - j),
        ((-1 : ℤ) ^ r) * (t.choose j : ℤ) * (((t - j).choose r : ℕ) : ℤ)) =
        (t.choose j : ℤ) * ∑ r ∈ range ((t - j) + 1),
          ((-1 : ℤ) ^ r) * (((t - j).choose r : ℕ) : ℤ) := by
      rw [show t + 1 - j = (t - j) + 1 by omega, Finset.mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    rw [hfactor, Int.alternating_sum_range_choose]
    by_cases hEq : t = j
    · subst j
      simp
    · have hsub : t - j ≠ 0 := by omega
      rw [if_neg hsub, mul_zero, if_neg hEq]
  · have hlt : t < j := Nat.lt_of_not_ge hj
    rw [if_neg (Nat.ne_of_lt hlt)]
    dsimp [A]
    apply sum_eq_zero
    intro k hk
    have hkt : k ≤ t := Nat.le_of_lt_succ (mem_range.mp hk)
    have hkj : k < j := lt_of_le_of_lt hkt hlt
    rw [Nat.choose_eq_zero_of_lt hkj]
    simp

lemma powerset_alternating_choose {ι : Type*} [DecidableEq ι] (T : Finset ι) (j : ℕ) :
    (∑ S ∈ T.powerset, ((-1 : ℤ) ^ (S.card + j)) * ((S.card.choose j : ℕ) : ℤ)) =
      if T.card = j then 1 else 0 := by
  classical
  let f : ℕ → ℤ := fun k => ((-1 : ℤ) ^ (k + j)) * ((k.choose j : ℕ) : ℤ)
  change (∑ S ∈ T.powerset, f S.card) = _
  rw [sum_powerset_apply_card]
  have h := A_eq T.card j
  dsimp [A, f] at h ⊢
  simpa [nsmul_eq_mul', Nat.cast_mul, mul_assoc, mul_comm, mul_left_comm] using h

noncomputable def badSet {ι α : Type*} [Fintype ι] [Fintype α]
    (p : α → ι → Prop) (x : α) : Finset ι := by
  classical
  exact Finset.univ.filter (p x)

noncomputable def commonBad {ι α : Type*} [Fintype ι] [Fintype α]
    (p : α → ι → Prop) (S : Finset ι) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => ∀ i ∈ S, p x i)

noncomputable def exactCount {ι α : Type*} [Fintype ι] [Fintype α]
    (p : α → ι → Prop) (j : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun x => (badSet p x).card = j)).card

lemma mem_badSet {ι α : Type*} [Fintype ι] [Fintype α]
    (p : α → ι → Prop) (x : α) (i : ι) : i ∈ badSet p x ↔ p x i := by
  classical
  simp [badSet]

lemma mem_commonBad {ι α : Type*} [Fintype ι] [Fintype α]
    (p : α → ι → Prop) (S : Finset ι) (x : α) :
    x ∈ commonBad p S ↔ ∀ i ∈ S, p x i := by
  classical
  simp [commonBad]

lemma card_commonBad {ι α : Type*} [DecidableEq α] [Fintype ι] [Fintype α]
    (p : α → ι → Prop) (S : Finset ι) :
    ((commonBad p S).card : ℤ) =
      ∑ x : α, if x ∈ commonBad p S then (1 : ℤ) else 0 := by
  classical
  have hfilter : Finset.univ.filter (fun x => x ∈ commonBad p S) = commonBad p S := by
    ext x
    simp [mem_commonBad]
  have h : (((Finset.univ.filter (fun x => x ∈ commonBad p S)).card : ℕ) : ℤ) =
      ∑ x ∈ (Finset.univ : Finset α), if x ∈ commonBad p S then (1 : ℤ) else 0 :=
    Finset.natCast_card_filter _ _
  rw [hfilter] at h
  exact h

lemma card_exactCount {ι α : Type*} [Fintype ι] [Fintype α]
    (p : α → ι → Prop) (j : ℕ) :
    (exactCount p j : ℤ) =
      ∑ x : α, if (badSet p x).card = j then (1 : ℤ) else 0 := by
  classical
  exact Finset.natCast_card_filter _ _

lemma sum_powerset_indicator {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    [Fintype ι] [Fintype α] (p : α → ι → Prop) (x : α) (j : ℕ) :
    (∑ S ∈ (Finset.univ : Finset ι).powerset,
      ((-1 : ℤ) ^ (S.card + j)) * ((S.card.choose j : ℕ) : ℤ) *
        (if x ∈ commonBad p S then (1 : ℤ) else 0)) =
      if (badSet p x).card = j then 1 else 0 := by
  classical
  let T := badSet p x
  have hpow : T.powerset ⊆ (Finset.univ : Finset ι).powerset :=
    Finset.powerset_mono.mpr (Finset.subset_univ T)
  have hleft :
      (∑ S ∈ T.powerset, ((-1 : ℤ) ^ (S.card + j)) * ((S.card.choose j : ℕ) : ℤ)) =
      ∑ S ∈ T.powerset, ((-1 : ℤ) ^ (S.card + j)) * ((S.card.choose j : ℕ) : ℤ) *
        (if x ∈ commonBad p S then (1 : ℤ) else 0) := by
    apply sum_congr rfl
    intro S hS
    have hST : S ⊆ T := Finset.mem_powerset.mp hS
    have hall : ∀ i ∈ S, p x i := by
      intro i hi
      exact (mem_badSet p x i).mp (hST hi)
    have hx : x ∈ commonBad p S := (mem_commonBad p S x).mpr hall
    rw [if_pos hx, mul_one]
  have hrestrict :
      (∑ S ∈ T.powerset, ((-1 : ℤ) ^ (S.card + j)) * ((S.card.choose j : ℕ) : ℤ) *
        (if x ∈ commonBad p S then (1 : ℤ) else 0)) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        ((-1 : ℤ) ^ (S.card + j)) * ((S.card.choose j : ℕ) : ℤ) *
          (if x ∈ commonBad p S then (1 : ℤ) else 0) := by
    apply Finset.sum_subset hpow
    intro S _ hSN
    have hnot : ¬ S ⊆ T := by
      intro h
      apply hSN
      exact Finset.mem_powerset.mpr h
    have hnotmem : x ∉ commonBad p S := by
      intro hmem
      apply hnot
      have hall : ∀ i ∈ S, p x i := (mem_commonBad p S x).mp hmem
      intro i hi
      exact (mem_badSet p x i).mpr (hall i hi)
    rw [if_neg hnotmem, mul_zero]
  rw [← hrestrict, ← hleft]
  exact powerset_alternating_choose T j

theorem exactCount_eq_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    [Fintype ι] [Fintype α] (p : α → ι → Prop) (j : ℕ) :
    (exactCount p j : ℤ) =
      ∑ S ∈ (Finset.univ : Finset ι).powerset,
        ((-1 : ℤ) ^ (S.card + j)) * ((S.card.choose j : ℕ) : ℤ) *
          ((commonBad p S).card : ℤ) := by
  classical
  rw [card_exactCount]
  simp_rw [card_commonBad]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  exact (sum_powerset_indicator p x j).symm

end Mobius

open Classical

def satBadSet {n : ℕ} (cs : List (Clause n)) (x : Assignment n) :
    Finset (Fin cs.length) :=
  Finset.univ.filter fun i => satClauseB x cs[i.1] = false

lemma satBadSet_eq_badSet {n : ℕ} (cs : List (Clause n)) (x : Assignment n) :
    satBadSet cs x = Mobius.badSet (fun x i => ¬ satClause x (cs.get i)) x := by
  classical
  ext i
  simp only [satBadSet, Mobius.badSet, Finset.mem_filter, Finset.mem_univ, true_and,
    List.get_eq_getElem]
  by_cases h : satClause x cs[i.1]
  · have hb : satClauseB x cs[i.1] = true := (satClauseB_iff x _).mpr h
    simp [h, hb]
  · have hb : satClauseB x cs[i.1] = false := by
      cases hB : satClauseB x cs[i.1] with
      | false => rfl
      | true => exact False.elim (h ((satClauseB_iff x _).mp hB))
    simp [h, hb]

lemma card_satBadSet_eq_sum {n : ℕ} (cs : List (Clause n)) (x : Assignment n) :
    (satBadSet cs x).card =
      ∑ i : Fin cs.length, if satClauseB x cs[i.1] = true then 0 else 1 := by
  rw [satBadSet, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : satClauseB x cs[i.1] = true
  · simp [h]
  · simp [h]

lemma card_satBadSet {n : ℕ} (cs : List (Clause n)) (x : Assignment n) :
    (satBadSet cs x).card = energyL x cs := by
  classical
  induction cs with
  | nil =>
      rw [card_satBadSet_eq_sum]
      simp [energyL]
  | cons c cs ih =>
      have ihSum : (∑ i : Fin cs.length, if satClauseB x cs[i.1] = true then 0 else 1) =
          energyL x cs := by
        rw [← card_satBadSet_eq_sum, ih]
      rw [card_satBadSet_eq_sum]
      simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]
      rw [ihSum]
      simp [energyL]

def satExactCount {n : ℕ} (F : Formula n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Assignment n => (satBadSet F.clauses x).card = j).card

def energyExactCount {n : ℕ} (F : Formula n) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Assignment n => energy x F = j).card

lemma energyExactCount_eq_satExactCount {n : ℕ} (F : Formula n) (j : ℕ) :
    energyExactCount F j = satExactCount F j := by
  classical
  unfold energyExactCount satExactCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [card_satBadSet]
  rfl

lemma satExactCount_eq_exactCount {n : ℕ} (F : Formula n) (j : ℕ) :
    satExactCount F j = Mobius.exactCount
      (fun x i => ¬ satClause x (F.clauses.get i)) j := by
  classical
  unfold satExactCount Mobius.exactCount
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [satBadSet_eq_badSet]

def selectedLits {n : ℕ} (cs : List (Clause n)) (S : Finset (Fin cs.length)) :
    Finset (Lit n) :=
  S.biUnion fun i => cs[i.1].toFinset

def selectedVars {n : ℕ} (cs : List (Clause n)) (S : Finset (Fin cs.length)) :
    Finset (Fin n) :=
  (selectedLits cs S).image Prod.fst

def consistent {n : ℕ} (L : Finset (Lit n)) : Prop :=
  ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁.1 = l₂.1 → l₁.2 = l₂.2

lemma mem_selectedLits {n : ℕ} {cs : List (Clause n)} {S : Finset (Fin cs.length)}
    {l : Lit n} : l ∈ selectedLits cs S ↔ ∃ i ∈ S, l ∈ cs[i.1] := by
  simp [selectedLits]

lemma mem_selectedVars {n : ℕ} {cs : List (Clause n)} {S : Finset (Fin cs.length)}
    {v : Fin n} : v ∈ selectedVars cs S ↔ ∃ l ∈ selectedLits cs S, l.1 = v := by
  simp [selectedVars]

lemma not_satClause_iff {n : ℕ} (x : Assignment n) (c : Clause n) :
    ¬ satClause x c ↔ ∀ l ∈ c, x l.1 = !l.2 := by
  constructor
  · intro h l hl
    have hne : x l.1 ≠ l.2 := by
      intro heq
      apply h
      exact ⟨l, hl, heq⟩
    exact Bool.eq_not_iff.mpr hne
  · intro h
    intro hex
    obtain ⟨l, hl, heq⟩ := hex
    have hx := h l hl
    exact (Bool.eq_not_iff.mp hx) heq

lemma mem_commonBad_iff_selected {n : ℕ} (cs : List (Clause n))
    (S : Finset (Fin cs.length)) (x : Assignment n) :
    x ∈ Mobius.commonBad (fun x i => ¬ satClause x (cs.get i)) S ↔
      ∀ l ∈ selectedLits cs S, x l.1 = !l.2 := by
  classical
  rw [Mobius.mem_commonBad]
  simp only [List.get_eq_getElem]
  constructor
  · intro h l hl
    obtain ⟨i, hiS, hli⟩ := mem_selectedLits.mp hl
    have hi := h i hiS
    exact ((not_satClause_iff x cs[i.1]).mp hi) l hli
  · intro h i hiS
    rw [not_satClause_iff]
    intro l hl
    apply h l
    exact mem_selectedLits.mpr ⟨i, hiS, hl⟩

noncomputable def requiredValue {n : ℕ} (L : Finset (Lit n)) (v : Fin n) : Bool :=
  if h : ∃ l ∈ L, l.1 = v then !(Classical.choose h).2 else false

lemma requiredValue_of_mem {n : ℕ} {L : Finset (Lit n)} (hcons : consistent L)
    {l : Lit n} (hl : l ∈ L) : requiredValue L l.1 = !l.2 := by
  classical
  have hex : ∃ l' ∈ L, l'.1 = l.1 := ⟨l, hl, rfl⟩
  unfold requiredValue
  rw [dif_pos hex]
  have hp : l.2 = (Classical.choose hex).2 :=
    hcons l hl _ (Classical.choose_spec hex).1 (Classical.choose_spec hex).2.symm
  rw [hp]

lemma requiredConstraints_iff {n : ℕ} {L : Finset (Lit n)} (hcons : consistent L)
    (x : Assignment n) :
    (∀ l ∈ L, x l.1 = !l.2) ↔
      ∀ v ∈ L.image Prod.fst, x v = requiredValue L v := by
  constructor
  · intro h v hv
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
    rw [requiredValue_of_mem hcons hl]
    exact h l hl
  · intro h l hl
    have hv : l.1 ∈ L.image Prod.fst := Finset.mem_image.mpr ⟨l, hl, rfl⟩
    exact (h l.1 hv).trans (requiredValue_of_mem hcons hl)

lemma card_fixed_subtype {n : ℕ} (s : Finset (Fin n)) (a : Assignment n) :
    Fintype.card {x : Assignment n // ∀ v ∈ s, x v = a v} = 2 ^ (n - s.card) := by
  classical
  let p : Fin n → Prop := fun v => v ∈ s
  let x0 : {v // p v} → Bool := fun v => a v
  let e1 : {x : Assignment n // ∀ v ∈ s, x v = a v} ≃
      {x : Assignment n // x ∘ Subtype.val = x0} :=
    Equiv.subtypeEquivRight fun x => by
      constructor
      · intro h
        funext v
        exact h v v.property
      · intro h v hv
        exact congrFun h ⟨v, hv⟩
  have he := e1.trans (Equiv.subtypePreimage p x0)
  rw [Fintype.card_congr he, Fintype.card_fun, Fintype.card_bool]
  congr 1
  rw [Fintype.card_subtype_compl]
  have hp : Fintype.card {v // p v} = s.card := by
    simp [p]
  rw [hp, Fintype.card_fin]

lemma commonBad_card_of_consistent {n : ℕ} (cs : List (Clause n))
    (S : Finset (Fin cs.length)) (hcons : consistent (selectedLits cs S)) :
    (Mobius.commonBad (fun x i => ¬ satClause x (cs.get i)) S).card =
      2 ^ (n - (selectedVars cs S).card) := by
  classical
  have hconstraints (x : Assignment n) :
      (∀ l ∈ selectedLits cs S, x l.1 = !l.2) ↔
        ∀ v ∈ selectedVars cs S, x v = requiredValue (selectedLits cs S) v := by
    simpa [selectedVars] using requiredConstraints_iff hcons x
  have hfilter :
      Finset.univ.filter (fun x : Assignment n =>
        ∀ v ∈ selectedVars cs S, x v = requiredValue (selectedLits cs S) v) =
      Mobius.commonBad (fun x i => ¬ satClause x (cs.get i)) S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_commonBad_iff_selected]
    exact (hconstraints x).symm
  calc
    (Mobius.commonBad (fun x i => ¬ satClause x (cs.get i)) S).card =
        (Finset.univ.filter (fun x : Assignment n =>
          ∀ v ∈ selectedVars cs S, x v = requiredValue (selectedLits cs S) v)).card := by
            rw [hfilter]
    _ = Fintype.card {x : Assignment n // ∀ v ∈ selectedVars cs S,
          x v = requiredValue (selectedLits cs S) v} :=
      (Fintype.card_subtype _).symm
    _ = 2 ^ (n - (selectedVars cs S).card) := card_fixed_subtype _ _

lemma commonBad_card_of_not_consistent {n : ℕ} (cs : List (Clause n))
    (S : Finset (Fin cs.length)) (h : ¬ consistent (selectedLits cs S)) :
    (Mobius.commonBad (fun x i => ¬ satClause x (cs.get i)) S).card = 0 := by
  classical
  have hempty : Mobius.commonBad (fun x i => ¬ satClause x (cs.get i)) S = ∅ := by
    rw [Finset.eq_empty_iff_forall_not_mem]
    intro x hx
    unfold consistent at h
    push_neg at h
    obtain ⟨l₁, hl₁, l₂, hl₂, hv, hp⟩ := h
    have hall := (mem_commonBad_iff_selected cs S x).mp hx
    have h₁ := hall l₁ hl₁
    have h₂ := hall l₂ hl₂
    apply hp
    apply Bool.not_inj
    calc
      (!l₁.2) = x l₁.1 := h₁.symm
      _ = x l₂.1 := by rw [hv]
      _ = (!l₂.2) := h₂
  rw [hempty, Finset.card_empty]

noncomputable def subsetG {n : ℕ} (cs : List (Clause n)) (S : Finset (Fin cs.length)) : ℕ :=
  if consistent (selectedLits cs S) then 2 ^ (n - (selectedVars cs S).card) else 0

lemma commonBad_card_eq_subsetG {n : ℕ} (cs : List (Clause n))
    (S : Finset (Fin cs.length)) :
    (Mobius.commonBad (fun x i => ¬ satClause x (cs.get i)) S).card =
      subsetG cs S := by
  classical
  by_cases h : consistent (selectedLits cs S)
  · rw [subsetG, if_pos h]
    exact commonBad_card_of_consistent cs S h
  · rw [subsetG, if_neg h]
    exact commonBad_card_of_not_consistent cs S h

theorem energyExactCount_eq_sum {n : ℕ} (F : Formula n) (j : ℕ) :
    (energyExactCount F j : ℤ) =
      ∑ S ∈ (Finset.univ : Finset (Fin F.clauses.length)).powerset,
        ((-1 : ℤ) ^ (S.card + j)) * ((S.card.choose j : ℕ) : ℤ) *
          ((Mobius.commonBad
            (fun x i => ¬ satClause x (F.clauses.get i)) S).card : ℤ) := by
  rw [energyExactCount_eq_satExactCount, satExactCount_eq_exactCount]
  exact Mobius.exactCount_eq_sum _ _

theorem energyExactCount_eq_sum_subsetG {n : ℕ} (F : Formula n) (j : ℕ) :
    (energyExactCount F j : ℤ) =
      ∑ S ∈ (Finset.univ : Finset (Fin F.clauses.length)).powerset,
        ((-1 : ℤ) ^ (S.card + j)) * ((S.card.choose j : ℕ) : ℤ) *
          (subsetG F.clauses S : ℤ) := by
  classical
  rw [energyExactCount_eq_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [commonBad_card_eq_subsetG]

theorem coeff_genPoly_eq_energyExactCount {n : ℕ} (F : Formula n) (j : ℕ) :
    (genPoly F).coeff j = energyExactCount F j := by
  classical
  simp only [genPoly, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
  rw [energyExactCount]
  simp [eq_comm, Finset.sum_boole]

end SatFormal
