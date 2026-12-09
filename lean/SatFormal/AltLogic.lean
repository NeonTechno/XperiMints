/-
SatFormal.AltLogic : alternative logical laws for 3-SAT (Experiment A, Part II
of the cross-environmental investigation).

Machine-checked results:

  * Kleene strong three-valued logic (`KVal = {tt, ff, unk}` with strong
    Kleene disjunction `kOr`): a clause evaluates to `tt` exactly when some
    literal is Boolean-determined true, so demanding *all* clauses to be `tt`
    is equivalent to ordinary Boolean satisfiability (`kleene_sat_iff`).
    The third truth value adds no decision power: 3-valued evaluation is a
    conservative extension of Boolean SAT, not a new algorithm.

  * Łukasiewicz / fuzzy semantics with truth values in `[0,1] ⊂ ℚ`, literal
    value `lval`, clause value = max of literal values, formula value = min
    of clause values: at the constant assignment `x ≡ 1/2` every literal has
    value `1/2`, hence every nonempty clause has value `1/2`
    (`lukasiewicz_clause_half`) and any satisfaction threshold `t ≤ 1/2` is
    met *unconditionally* (`lukasiewicz_threshold_trivial`).  The capstone
    `lukasiewicz_accepts_unsatisfiable` exhibits a concrete unsatisfiable
    formula that the fuzzy threshold test accepts: fuzzy threshold semantics
    cannot distinguish satisfiable from unsatisfiable 3-CNF.  This is a
    rigorous negative result for the "fuzzy/multi-valued logic makes SAT
    easier" hypothesis, complementing the numerical finding of E14
    (`sat_research/alt_laws.py`).
-/
import Mathlib
import SatFormal.Basic

namespace SatFormal.AltLogic

/-! ## Kleene strong three-valued logic -/

/-- The three Kleene truth values: determined true, determined false,
undetermined. -/
inductive KVal where
  | tt | ff | unk

/-- Kleene negation. -/
def kNeg : KVal → KVal
  | .tt => .ff
  | .ff => .tt
  | .unk => .unk

theorem kNeg_involution (v : KVal) : kNeg (kNeg v) = v := by cases v <;> rfl

/-- Strong Kleene disjunction: `tt` absorbs, otherwise the second argument
wins (`unk ∨ ff = unk`, `unk ∨ unk = unk`, `unk ∨ tt = tt`). -/
def kOr : KVal → KVal → KVal
  | .tt, _ => .tt
  | .ff, v => v
  | .unk, v => v

/-- Kleene value of a literal under Boolean assignment `x`. -/
def klit {n : ℕ} (x : Assignment n) (l : Lit n) : KVal :=
  if l.2 then (if x l.1 then KVal.tt else KVal.ff)
         else (if x l.1 then KVal.ff else KVal.tt)

/-- Kleene value of a clause: strong disjunction of its literal values. -/
def kleeneClauseValue {n : ℕ} (x : Assignment n) (c : Clause n) : KVal :=
  c.foldr (fun l acc => kOr (klit x l) acc) KVal.ff

/-- Kleene satisfaction: every clause evaluates to the *determined* truth
value `tt`. -/
def kleeneSat {n : ℕ} (x : Assignment n) (F : Formula n) : Prop :=
  ∀ c ∈ F.clauses, kleeneClauseValue x c = KVal.tt

theorem klit_tt {n : ℕ} (x : Assignment n) (l : Lit n) :
    klit x l = KVal.tt ↔ satLit x l := by
  cases hl : l.2 <;> cases hx : x l.1 <;> simp [klit, satLit, hl, hx]

/-- A clause over `l :: c` is satisfied iff its head literal is satisfied or
the tail is satisfied. -/
theorem satClause_cons {n : ℕ} (x : Assignment n) (l : Lit n) (c : Clause n) :
    satClause x (l :: c) ↔ satLit x l ∨ satClause x c := by
  constructor
  · rintro ⟨l', hl', hlit⟩
    rcases List.mem_cons.mp hl' with h0 | h0
    · exact Or.inl (by subst h0; exact hlit)
    · exact Or.inr ⟨l', h0, hlit⟩
  · rintro (h | ⟨l', hl', hlit⟩)
    · exact ⟨l, by simp, h⟩
    · exact ⟨l', List.mem_cons_of_mem _ hl', hlit⟩

/-- A clause reaches the determined value `tt` exactly when it is
classically satisfied.  In particular a clause with no determined-true
literal never reaches `tt`. -/
theorem kleeneClauseValue_tt {n : ℕ} (x : Assignment n) (c : Clause n) :
    kleeneClauseValue x c = KVal.tt ↔ satClause x c := by
  induction c with
  | nil => simp [kleeneClauseValue, satClause]
  | cons l cs ih =>
    have hcons : kleeneClauseValue x (l :: cs)
        = kOr (klit x l) (kleeneClauseValue x cs) := rfl
    rw [hcons, satClause_cons x l cs]
    cases hval : klit x l with
    | tt =>
      exact ⟨fun _ => Or.inl ((klit_tt x l).mp hval), fun _ => rfl⟩
    | ff =>
      have hnl : ¬ satLit x l := by rw [← klit_tt x l, hval]; simp
      exact ⟨fun h => Or.inr (ih.mp h), fun h => ih.mpr (h.resolve_left hnl)⟩
    | unk =>
      have hnl : ¬ satLit x l := by rw [← klit_tt x l, hval]; simp
      exact ⟨fun h => Or.inr (ih.mp h), fun h => ih.mpr (h.resolve_left hnl)⟩

/-- **Kleene 3-valued SAT = Boolean SAT.**  The third truth value `unk`
provides no additional decision power: an assignment makes every clause
determined-true iff it is an ordinary satisfying assignment. -/
theorem kleene_sat_iff {n : ℕ} (F : Formula n) :
    (∃ x : Assignment n, kleeneSat x F) ↔ satisfiable F := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun c hc => (kleeneClauseValue_tt x c).mp (hx c hc)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, fun c hc => (kleeneClauseValue_tt x c).mpr (hx c hc)⟩

/-! ## Łukasiewicz / fuzzy semantics -/

/-- Fuzzy value of a literal: `v i` for a positive literal, `1 - v i` for a
negative one. -/
def lval {n : ℕ} (v : Fin n → ℚ) (l : Lit n) : ℚ :=
  if l.2 then v l.1 else 1 - v l.1

/-- At the constant `1/2` assignment every literal is exactly `1/2`. -/
theorem lukasiewicz_literal_half {n : ℕ} (l : Lit n) :
    lval (fun _ => (1/2 : ℚ)) l = 1/2 := by
  cases l with
  | mk i b => cases b <;> norm_num [lval]

/-- Fuzzy value of a clause: max of its literal values (0 for the empty
clause). -/
def lClauseValue {n : ℕ} (v : Fin n → ℚ) (c : Clause n) : ℚ :=
  c.foldr (fun l acc => max (lval v l) acc) 0

/-- Every clause has fuzzy value at most `1/2` at the constant `1/2`
assignment (the empty clause has value 0). -/
theorem lClauseValue_half_le {n : ℕ} (c : Clause n) :
    lClauseValue (fun _ => (1/2 : ℚ)) c ≤ 1/2 := by
  induction c with
  | nil =>
    show (0 : ℚ) ≤ 1/2
    norm_num
  | cons l cs ih =>
    have key : lClauseValue (fun _ => (1/2 : ℚ)) (l :: cs)
        = max (lval (fun _ => (1/2 : ℚ)) l)
              (lClauseValue (fun _ => (1/2 : ℚ)) cs) := rfl
    rw [key, lukasiewicz_literal_half]
    exact (max_le_iff).mpr ⟨le_refl _, ih⟩

/-- Every nonempty clause has fuzzy value exactly `1/2` at the constant
`1/2` assignment — regardless of the formula's satisfiability. -/
theorem lukasiewicz_clause_half {n : ℕ} :
    ∀ (c : Clause n), c ≠ [] →
      lClauseValue (fun _ => (1/2 : ℚ)) c = 1/2 := by
  intro c
  induction c with
  | nil => exact fun h => absurd rfl h
  | cons l cs _ih =>
    intro _
    have key : lClauseValue (fun _ => (1/2 : ℚ)) (l :: cs)
        = max (lval (fun _ => (1/2 : ℚ)) l)
              (lClauseValue (fun _ => (1/2 : ℚ)) cs) := rfl
    rw [key, lukasiewicz_literal_half,
      max_eq_left (lClauseValue_half_le cs)]

/-- Fuzzy value of a formula: min of its clause values (1 for the empty
clause list). -/
def lukSatValue {n : ℕ} (v : Fin n → ℚ) (F : Formula n) : ℚ :=
  F.clauses.foldr (fun c acc => min (lClauseValue v c) acc) 1

/-- A general lower-bound lemma for min-folds: if every element value and
the base are `≥ t`, so is the fold. -/
theorem foldr_min_ge {α : Type*} (val : α → ℚ) (t b : ℚ) (htb : t ≤ b) :
    ∀ l : List α, (∀ a ∈ l, t ≤ val a) →
      t ≤ l.foldr (fun a acc => min (val a) acc) b := by
  intro l
  induction l with
  | nil => intro _; exact htb
  | cons a as ih =>
    intro h
    have h1 : t ≤ val a := h a (by simp)
    have h2 : t ≤ as.foldr (fun a acc => min (val a) acc) b :=
      ih fun a' h' => h a' (List.mem_cons_of_mem _ h')
    exact le_min h1 h2

/-- **Fuzzy threshold semantics is blind.**  For *any* formula with nonempty
clauses — satisfiable or not — the constant `1/2` assignment reaches every
threshold `t ≤ 1/2`.  No choice of threshold in `(0, 1/2]` separates
satisfiable from unsatisfiable instances: the decision rule always says
"yes". -/
theorem lukasiewicz_threshold_trivial {n : ℕ} (F : Formula n)
    (hF : ∀ c ∈ F.clauses, c ≠ []) (t : ℚ) (_ht1 : 0 < t) (ht2 : t ≤ 1/2) :
    t ≤ lukSatValue (fun _ => (1/2 : ℚ)) F := by
  refine foldr_min_ge (fun c => lClauseValue (fun _ => (1/2 : ℚ)) c) t 1
    (le_trans ht2 (by norm_num)) F.clauses ?_
  intro c hc
  show t ≤ lClauseValue (fun _ => (1/2 : ℚ)) c
  rw [lukasiewicz_clause_half c (hF c hc)]
  exact ht2

/-- A concrete unsatisfiable 1-variable formula: `x₀ ∧ ¬x₀`. -/
def contradictionFormula : Formula 1 where
  clauses := [[(0, true)], [(0, false)]]

/-- Singleton-clause characterization, used to expose the contradiction. -/
theorem satClause_singleton {n : ℕ} (x : Assignment n) (i : Fin n) (b : Bool) :
    satClause x [(i, b)] ↔ x i = b := by
  constructor
  · rintro ⟨l, hl, hlit⟩
    simp only [List.mem_singleton] at hl
    subst hl
    simpa using hlit
  · intro h
    exact ⟨(i, b), by simp, h⟩

theorem not_satisfiable_contradictionFormula :
    ¬ satisfiable contradictionFormula := by
  rintro ⟨x, hx⟩
  have h1 := hx [(0, true)] (by simp [contradictionFormula])
  have h2 := hx [(0, false)] (by simp [contradictionFormula])
  have e1 : x 0 = true := (satClause_singleton x 0 true).mp h1
  have e2 : x 0 = false := (satClause_singleton x 0 false).mp h2
  rw [e1] at e2
  exact absurd e2 (by simp)

/-- **Capstone negative result.**  The fuzzy threshold test accepts the
constant-`1/2` valuation on a formula that is *provably unsatisfiable*:
changing the laws of logic to Łukasiewicz's continuum does not expose SAT
structure — it destroys the distinction the problem is about. -/
theorem lukasiewicz_accepts_unsatisfiable (t : ℚ) (ht1 : 0 < t) (ht2 : t ≤ 1/2) :
    (t ≤ lukSatValue (fun _ => (1/2 : ℚ)) contradictionFormula) ∧
    ¬ satisfiable contradictionFormula :=
  ⟨lukasiewicz_threshold_trivial contradictionFormula
      (fun c hc => by
        simp only [contradictionFormula, List.mem_cons] at hc
        rcases hc with h | h
        · rw [h]; simp
        · rcases h with h | h
          · rw [h]; simp
          · simp at h) t ht1 ht2,
   not_satisfiable_contradictionFormula⟩

end SatFormal.AltLogic
