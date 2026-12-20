import Mathlib
import SatFormal.Mobius

namespace SatFormal

open Classical
open Finset

def clauseVars {n : ℕ} (c : Clause n) : Finset (Fin n) :=
  c.toFinset.image Prod.fst

noncomputable def futureSet {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (x : Assignment n) : Finset (Fin cs.length) :=
  univ.filter fun i => (∃ v ∈ clauseVars cs[i.1], v ∈ R) ∧ ¬ satClause x cs[i.1]

noncomputable def closingSet {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (v : Fin n) (x : Assignment n) : Finset (Fin cs.length) :=
  univ.filter fun i => v ∈ clauseVars cs[i.1] ∧
    (∀ u ∈ clauseVars cs[i.1], u ∉ R.erase v) ∧ ¬ satClause x cs[i.1]

noncomputable def futureViolations {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (x : Assignment n) : ℕ := (futureSet cs R x).card

noncomputable def closedViolations {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (v : Fin n) (x : Assignment n) : ℕ := (closingSet cs R v x).card

lemma futureSet_partition {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (v : Fin n) (hv : v ∈ R) (x : Assignment n) :
    futureSet cs R x = futureSet cs (R.erase v) x ∪ closingSet cs R v x := by
  classical
  ext i
  simp only [futureSet, closingSet, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨⟨u, hu, huR⟩, hsat⟩
    by_cases hrem : ∃ w ∈ clauseVars cs[i.1], w ∈ R.erase v
    · exact Or.inl ⟨hrem, hsat⟩
    · right
      have hvmem : v ∈ clauseVars cs[i.1] := by
        by_contra hnv
        apply hrem
        have hne : u ≠ v := by
          intro heq
          subst u
          exact hnv hu
        exact ⟨u, hu, mem_erase.mpr ⟨hne, huR⟩⟩
      have hnone : ∀ w ∈ clauseVars cs[i.1], w ∉ R.erase v := by
        intro w hw hwR
        apply hrem
        exact ⟨w, hw, hwR⟩
      exact ⟨hvmem, hnone, hsat⟩
  · intro h
    rcases h with (⟨hrem, hsat⟩ | ⟨hvmem, _, hsat⟩)
    · obtain ⟨w, hw, hwR⟩ := hrem
      exact ⟨⟨w, hw, mem_of_mem_erase hwR⟩, hsat⟩
    · exact ⟨⟨v, hvmem, hv⟩, hsat⟩

lemma futureSet_disjoint_closing {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (v : Fin n) (x : Assignment n) :
    Disjoint (futureSet cs (R.erase v) x) (closingSet cs R v x) := by
  classical
  rw [disjoint_left]
  intro i hi hi'
  simp only [futureSet, closingSet, mem_filter, mem_univ, true_and] at hi hi'
  obtain ⟨⟨u, hu, huR⟩, _⟩ := hi
  exact hi'.2.1 u hu huR

lemma futureViolations_partition {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (v : Fin n) (hv : v ∈ R) (x : Assignment n) :
    futureViolations cs R x =
      closedViolations cs R v x + futureViolations cs (R.erase v) x := by
  classical
  unfold futureViolations closedViolations
  rw [futureSet_partition cs R v hv x,
    card_union_of_disjoint (futureSet_disjoint_closing cs R v x)]
  omega

def extendsOn {n : ℕ} (P : Finset (Fin n)) (a x : Assignment n) : Prop :=
  ∀ v ∈ P, x v = a v

noncomputable def residual {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (a : Assignment n) (k : ℕ) : Polynomial ℕ :=
  ∑ x : Assignment n, if extendsOn (univ \ R) a x then
    Polynomial.X ^ (k + futureViolations cs R x) else 0

noncomputable def eliminationDP {n : ℕ} (cs : List (Clause n)) :
    ℕ → Finset (Fin n) → Assignment n → ℕ → Polynomial ℕ
  | 0, _, _, k => Polynomial.X ^ k
  | fuel + 1, R, a, k =>
      if h : R.Nonempty then
        let v := h.choose
        ∑ b : Bool, eliminationDP cs fuel (R.erase v) (Function.update a v b)
          (k + closedViolations cs R v (Function.update a v b))
      else Polynomial.X ^ k

lemma residual_empty {n : ℕ} (cs : List (Clause n)) (a : Assignment n) (k : ℕ) :
    residual cs ∅ a k = Polynomial.X ^ k := by
  classical
  unfold residual
  calc
    (∑ x : Assignment n, if extendsOn (univ \ (∅ : Finset (Fin n))) a x then
        Polynomial.X ^ (k + futureViolations cs ∅ x) else 0) =
        if extendsOn (univ \ (∅ : Finset (Fin n))) a a then
          Polynomial.X ^ (k + futureViolations cs ∅ a) else 0 := by
      apply Fintype.sum_eq_single a
      intro x hxa
      have hn : ¬ extendsOn (univ \ (∅ : Finset (Fin n))) a x := by
        intro h
        apply hxa
        funext v
        exact h v (mem_univ v)
      have hn' : ¬ extendsOn univ a x := by
        simpa using hn
      simp [hn']
    _ = Polynomial.X ^ k := by
      simp [extendsOn, futureViolations, futureSet]

lemma mem_clauseVars {n : ℕ} {c : Clause n} {v : Fin n} :
    v ∈ clauseVars c ↔ ∃ l ∈ c, l.1 = v := by
  simp [clauseVars]

lemma satClause_congr_of_values {n : ℕ} {c : Clause n} {x y : Assignment n}
    (h : ∀ l ∈ c, x l.1 = y l.1) : satClause x c ↔ satClause y c := by
  constructor
  · rintro ⟨l, hl, hlx⟩
    change x l.1 = l.2 at hlx
    exact ⟨l, hl, (h l hl).symm.trans hlx⟩
  · rintro ⟨l, hl, hly⟩
    change y l.1 = l.2 at hly
    exact ⟨l, hl, (h l hl).trans hly⟩

lemma closedViolations_congr {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (v : Fin n) {x y : Assignment n} (hxy : ∀ u, u ∉ R → x u = y u)
    (hv : x v = y v) : closedViolations cs R v x = closedViolations cs R v y := by
  classical
  have hset : closingSet cs R v x = closingSet cs R v y := by
    unfold closingSet
    apply Finset.filter_congr
    intro i _
    by_cases hC : v ∈ clauseVars cs[i.1] ∧
        (∀ u ∈ clauseVars cs[i.1], u ∉ R.erase v)
    · have hs : satClause x cs[i.1] ↔ satClause y cs[i.1] := by
        apply satClause_congr_of_values
        intro l hl
        have hlv : l.1 ∈ clauseVars cs[i.1] := mem_clauseVars.mpr ⟨l, hl, rfl⟩
        by_cases hvl : l.1 = v
        · rw [hvl]
          exact hv
        · have hnotR : l.1 ∉ R := by
            intro hR
            exact hC.2 l.1 hlv (mem_erase.mpr ⟨hvl, hR⟩)
          exact hxy l.1 hnotR
      simp [hC, hs]
    · constructor
      · intro h
        exact (hC ⟨h.1, h.2.1⟩).elim
      · intro h
        exact (hC ⟨h.1, h.2.1⟩).elim
  unfold closedViolations
  rw [hset]

lemma extendsOn_insert_update {n : ℕ} {P : Finset (Fin n)} {v : Fin n}
    (hv : v ∉ P) (a x : Assignment n) (b : Bool) :
    extendsOn (insert v P) (Function.update a v b) x ↔
      x v = b ∧ extendsOn P a x := by
  classical
  constructor
  · intro h
    constructor
    · have hv' := h v (mem_insert_self v P)
      simpa using hv'
    · intro w hw
      have hw' := h w (mem_insert_of_mem hw)
      have hne : w ≠ v := by
        intro heq
        subst w
        exact hv hw
      rwa [Function.update_noteq hne] at hw'
  · rintro ⟨hxv, hP⟩ w hw
    rcases mem_insert.mp hw with rfl | hwP
    · simpa using hxv
    · have hne : w ≠ v := by
        intro heq
        subst w
        exact hv hwP
      rw [Function.update_noteq hne]
      exact hP w hwP

lemma processed_erase_insert {n : ℕ} (R : Finset (Fin n)) (v : Fin n) :
    univ \ R.erase v = insert v (univ \ R) := by
  classical
  ext w
  by_cases hwv : w = v
  · subst w
    simp
  · simp [hwv]

lemma residual_step {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (v : Fin n) (hv : v ∈ R) (a : Assignment n) (k : ℕ) :
    residual cs R a k =
      ∑ b : Bool, residual cs (R.erase v) (Function.update a v b)
        (k + closedViolations cs R v (Function.update a v b)) := by
  classical
  let P := univ \ R
  have hvP : v ∉ P := by
    simp [P, hv]
  have hclosed (x : Assignment n) (hP : extendsOn P a x) (b : Bool) (hb : x v = b) :
      closedViolations cs R v (Function.update a v b) = closedViolations cs R v x := by
    apply closedViolations_congr cs R v
    · intro u hu
      have hune : u ≠ v := by
        intro heq
        subst u
        exact hu hv
      rw [Function.update_noteq hune]
      exact (hP u (by simp [P, hu])).symm
    · simpa using hb.symm
  unfold residual
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [processed_erase_insert]
  simp_rw [extendsOn_insert_update hvP]
  by_cases hP : extendsOn P a x
  · rw [if_pos hP]
    rw [Fintype.sum_eq_single (x v)]
    · rw [if_pos ⟨rfl, hP⟩]
      have hc := hclosed x hP (x v) rfl
      have hf := futureViolations_partition cs R v hv x
      rw [hc]
      congr 1
      omega
    · intro b hbne
      rw [if_neg]
      intro hb
      exact hbne hb.1.symm
  · rw [if_neg hP]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro hcond
    exact hP hcond.2

lemma eliminationDP_eq_residual {n : ℕ} (cs : List (Clause n)) (fuel : ℕ)
    (R : Finset (Fin n)) (a : Assignment n) (k : ℕ) (hfuel : R.card ≤ fuel) :
    eliminationDP cs fuel R a k = residual cs R a k := by
  induction fuel generalizing R a k with
  | zero =>
      have hR : R = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
      subst R
      simp [eliminationDP, residual_empty]
  | succ fuel ih =>
      by_cases hR : R.Nonempty
      · let v := hR.choose
        have hv : v ∈ R := hR.choose_spec
        have hcard : (R.erase v).card ≤ fuel := by
          have hlt := card_erase_lt_of_mem hv
          omega
        rw [eliminationDP, dif_pos hR]
        dsimp only
        rw [residual_step cs R v hv a k]
        apply Finset.sum_congr rfl
        intro b _
        exact ih (R.erase v) (Function.update a v b)
          (k + closedViolations cs R v (Function.update a v b)) hcard
      · have hReq : R = ∅ := not_nonempty_iff_eq_empty.mp hR
        subst R
        simp [eliminationDP, residual_empty]

noncomputable def emptyClauses {n : ℕ} (cs : List (Clause n)) : Finset (Fin cs.length) :=
  univ.filter fun i => cs[i.1] = []

noncomputable def emptyClauseCount {n : ℕ} (cs : List (Clause n)) : ℕ :=
  (emptyClauses cs).card

lemma mem_satBadSet {n : ℕ} {cs : List (Clause n)} {x : Assignment n}
    {i : Fin cs.length} : i ∈ satBadSet cs x ↔ ¬ satClause x cs[i.1] := by
  classical
  rw [satBadSet_eq_badSet]
  simpa [List.get_eq_getElem] using
    (Mobius.mem_badSet (fun x i => ¬ satClause x (cs.get i)) x i)

lemma futureSet_univ {n : ℕ} (cs : List (Clause n)) (x : Assignment n) :
    futureSet cs univ x = (satBadSet cs x).filter fun i => cs[i.1] ≠ [] := by
  classical
  ext i
  simp only [futureSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨v, hv, hvR⟩, hsat⟩
    have hne : cs[i.1] ≠ [] := by
      intro hnil
      rw [hnil] at hv
      simp [clauseVars] at hv
    exact ⟨(mem_satBadSet.mpr hsat), hne⟩
  · rintro ⟨hsat, hne⟩
    have hsat' : ¬ satClause x cs[i.1] := mem_satBadSet.mp hsat
    have hvars : (clauseVars cs[i.1]).Nonempty := by
      cases hcl : cs[i.1] with
      | nil => exact (hne hcl).elim
      | cons l c =>
          exact ⟨l.1, mem_clauseVars.mpr ⟨l, by simp [hcl], rfl⟩⟩
    obtain ⟨v, hv⟩ := hvars
    exact ⟨⟨v, hv, by simp⟩, hsat'⟩

lemma emptyClauses_subset_satBadSet {n : ℕ} (cs : List (Clause n)) (x : Assignment n) :
    emptyClauses cs ⊆ satBadSet cs x := by
  classical
  intro i hi
  have hnil : cs[i.1] = [] := (mem_filter.mp hi).2
  exact mem_satBadSet.mpr (by simp [satClause, hnil])

lemma empty_add_future_eq_card_satBadSet {n : ℕ} (cs : List (Clause n))
    (x : Assignment n) :
    emptyClauseCount cs + futureViolations cs univ x = (satBadSet cs x).card := by
  classical
  have hempty : (emptyClauses cs).card =
      ((satBadSet cs x).filter fun i => cs[i.1] = []).card := by
    congr 1
    ext i
    simp only [emptyClauses, mem_filter, mem_univ, true_and]
    constructor
    · intro hi
      exact ⟨emptyClauses_subset_satBadSet cs x (mem_filter.mpr ⟨mem_univ i, hi⟩), hi⟩
    · intro hi
      exact hi.2
  unfold emptyClauseCount futureViolations
  rw [hempty, futureSet_univ]
  exact filter_card_add_filter_neg_card_eq_card (s := satBadSet cs x)
    (fun i => cs[i.1] = [])

lemma empty_add_future_eq_energy {n : ℕ} (F : Formula n) (x : Assignment n) :
    emptyClauseCount F.clauses + futureViolations F.clauses univ x = energy x F := by
  rw [empty_add_future_eq_card_satBadSet, card_satBadSet]
  rfl

theorem eliminationDP_initial_eq_genPoly {n : ℕ} (F : Formula n) :
    eliminationDP F.clauses (univ : Finset (Fin n)).card univ (fun _ => false)
      (emptyClauseCount F.clauses) = genPoly F := by
  classical
  rw [eliminationDP_eq_residual F.clauses (univ : Finset (Fin n)).card univ
    (fun _ => false) (emptyClauseCount F.clauses) (le_refl _)]
  unfold residual
  have hext (x : Assignment n) : extendsOn (univ \ (univ : Finset (Fin n))) (fun _ => false) x := by
    simp [extendsOn]
  simp_rw [if_pos (hext _)]
  rw [genPoly]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  exact empty_add_future_eq_energy F x

noncomputable def live {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n)) :
    Finset (Fin n) :=
  (univ \ R).filter fun w => ∃ c ∈ cs,
    w ∈ clauseVars c ∧ ∃ u ∈ clauseVars c, u ∈ R

lemma live_subset_processed {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n)) :
    live cs R ⊆ univ \ R := by
  intro w hw
  exact (mem_filter.mp hw).1

lemma live_erase_subset {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (v : Fin n) : live cs (R.erase v) ⊆ insert v (live cs R) := by
  intro w hw
  change w ∈ (univ \ R.erase v).filter _ at hw
  have hwP := (mem_filter.mp hw).1
  obtain ⟨c, hc, hwvars, u, huvars, huR⟩ := (mem_filter.mp hw).2
  by_cases hwv : w = v
  · subst w
    exact mem_insert_self v _
  · have hwR : w ∉ R := by
      intro hwR
      exact (mem_sdiff.mp hwP).2 (mem_erase.mpr ⟨hwv, hwR⟩)
    apply mem_insert_of_mem
    apply mem_filter.mpr
    constructor
    · exact mem_sdiff.mpr ⟨mem_univ w, hwR⟩
    · exact ⟨c, hc, hwvars, u, huvars, mem_of_mem_erase huR⟩

lemma closing_vars_subset_live {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (v : Fin n) (hv : v ∈ R) (i : Fin cs.length)
    (hi : v ∈ clauseVars cs[i.1] ∧ ∀ u ∈ clauseVars cs[i.1], u ∉ R.erase v) :
    clauseVars cs[i.1] ⊆ insert v (live cs R) := by
  intro w hw
  by_cases hwv : w = v
  · subst w
    exact mem_insert_self v _
  · have hwR : w ∉ R := by
      intro hwR
      exact hi.2 w hw (mem_erase.mpr ⟨hwv, hwR⟩)
    apply mem_insert_of_mem
    apply mem_filter.mpr
    constructor
    · exact mem_sdiff.mpr ⟨mem_univ w, hwR⟩
    · exact ⟨cs[i.1], List.getElem_mem cs i.1 i.2, hw, v, hi.1, hv⟩

lemma closedViolations_congr_live {n : ℕ} (cs : List (Clause n)) (R : Finset (Fin n))
    (v : Fin n) (hv : v ∈ R) {x y : Assignment n}
    (h : ∀ u ∈ insert v (live cs R), x u = y u) :
    closedViolations cs R v x = closedViolations cs R v y := by
  classical
  have hset : closingSet cs R v x = closingSet cs R v y := by
    unfold closingSet
    apply Finset.filter_congr
    intro i _
    by_cases hC : v ∈ clauseVars cs[i.1] ∧
        (∀ u ∈ clauseVars cs[i.1], u ∉ R.erase v)
    · have hs : satClause x cs[i.1] ↔ satClause y cs[i.1] := by
        apply satClause_congr_of_values
        intro l hl
        have hlv : l.1 ∈ clauseVars cs[i.1] := mem_clauseVars.mpr ⟨l, hl, rfl⟩
        exact h l.1 (closing_vars_subset_live cs R v hv i hC hlv)
      simp [hC, hs]
    · constructor
      · intro h'
        exact (hC ⟨h'.1, h'.2.1⟩).elim
      · intro h'
        exact (hC ⟨h'.1, h'.2.1⟩).elim
  unfold closedViolations
  rw [hset]

lemma eliminationDP_congr_live {n : ℕ} (cs : List (Clause n)) (fuel : ℕ)
    (R : Finset (Fin n)) (a b : Assignment n) (k : ℕ)
    (h : ∀ u ∈ live cs R, a u = b u) :
    eliminationDP cs fuel R a k = eliminationDP cs fuel R b k := by
  induction fuel generalizing R a b k with
  | zero => rfl
  | succ fuel ih =>
      by_cases hR : R.Nonempty
      · let v := hR.choose
        have hv : v ∈ R := hR.choose_spec
        rw [eliminationDP, dif_pos hR, eliminationDP, dif_pos hR]
        dsimp only
        apply Finset.sum_congr rfl
        intro bit _
        have hclose : closedViolations cs R v (Function.update a v bit) =
            closedViolations cs R v (Function.update b v bit) := by
          apply closedViolations_congr_live cs R v hv
          intro u hu
          rcases mem_insert.mp hu with rfl | huL
          · simp
          · have hne : u ≠ v := by
              intro heq
              subst u
              have hnot := live_subset_processed cs R huL
              exact (mem_sdiff.mp hnot).2 hv
            simp [Function.update_noteq hne, h u huL]
        rw [hclose]
        apply ih
        intro u hu
        have hu' := live_erase_subset cs R v hu
        rcases mem_insert.mp hu' with rfl | huL
        · simp
        · have hne : u ≠ v := by
            intro heq
            subst u
            have hnot := live_subset_processed cs R huL
            exact (mem_sdiff.mp hnot).2 hv
          simp [Function.update_noteq hne, h u huL]
      · have hReq : R = ∅ := not_nonempty_iff_eq_empty.mp hR
        subst R
        simp [eliminationDP]

end SatFormal
