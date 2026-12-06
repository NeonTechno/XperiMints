/-
SatFormal.Basic : SAT semantics and the clause-violation energy function.

Formalization A of the research programme:
  * Boolean assignments, literals, clauses, formulas, satisfaction;
  * `energy x F` = number of clauses violated by assignment `x`;
  * `energy x F = 0 ↔ x satisfies F`;
  * the minimum energy is `0` exactly when `F` is satisfiable.

Every proof below is complete: no `sorry`, no `admit`, no axioms.
-/
import Mathlib

namespace SatFormal

/-! ## Syntax and semantics -/

/-- A variable is an index into `Fin n`. -/
abbrev Var (n : ℕ) := Fin n

/-- A literal is a variable together with a polarity (`true` = positive). -/
abbrev Lit (n : ℕ) := Fin n × Bool

/-- A Boolean assignment to `n` variables. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-- A clause is a list of literals, interpreted disjunctively. -/
abbrev Clause (n : ℕ) := List (Lit n)

/-- A formula is a list of clauses, interpreted conjunctively. -/
structure Formula (n : ℕ) where
  clauses : List (Clause n)

/-- Prop-valued satisfaction of a literal. -/
def satLit {n : ℕ} (x : Assignment n) (l : Lit n) : Prop := x l.1 = l.2

/-- Boolean satisfaction of a literal (computable). -/
def satLitB {n : ℕ} (x : Assignment n) (l : Lit n) : Bool := x l.1 == l.2

/-- Boolean satisfaction of a clause (computable). -/
def satClauseB {n : ℕ} (x : Assignment n) (c : Clause n) : Bool := c.any (satLitB x)

/-- Prop-valued satisfaction of a clause. -/
def satClause {n : ℕ} (x : Assignment n) (c : Clause n) : Prop := ∃ l ∈ c, satLit x l

theorem satClauseB_iff {n : ℕ} (x : Assignment n) (c : Clause n) :
    satClauseB x c = true ↔ satClause x c := by
  simp [satClauseB, satClause, satLit, satLitB]

/-- Prop-valued satisfaction of a formula. -/
def satF {n : ℕ} (x : Assignment n) (F : Formula n) : Prop :=
  ∀ c ∈ F.clauses, satClause x c

/-! ## The energy function -/

/-- Energy of `x` on `F`: the number of clauses violated by `x`.
    Defined by recursion on the clause list so that no `List` library lemmas
    about `filter`/`length` are needed. -/
def energyL {n : ℕ} (x : Assignment n) : List (Clause n) → ℕ
  | [] => 0
  | c :: cs => (if satClauseB x c then 0 else 1) + energyL x cs

/-- Energy of `x` on the formula `F`. -/
def energy {n : ℕ} (x : Assignment n) (F : Formula n) : ℕ :=
  energyL x F.clauses

theorem energyL_zero_iff {n : ℕ} (x : Assignment n) (cs : List (Clause n)) :
    energyL x cs = 0 ↔ ∀ c ∈ cs, satClause x c := by
  induction cs with
  | nil => simp [energyL]
  | cons c cs ih =>
    constructor
    · intro h
      have h1 : (if satClauseB x c then 0 else 1) = 0 :=
        Nat.add_eq_zero_iff_eq_zero_and_eq_zero.mp h |>.1
      intro mem
      have hb : satClauseB x c = true := by
        cases hb : satClauseB x c with
        | true => rfl
        | false =>
          rw [if_neg (by simp [hb])] at h1
          simp at h1
      exact (satClauseB_iff x c).mp hb
    · intro h
      have hb : satClauseB x c = true :=
        (satClauseB_iff x c).mp (h c (List.mem_cons_self ..))
      have hcs : ∀ d ∈ cs, satClause x d := fun d hd => h d (List.mem_cons_of_mem _ hd)
      rw [if_pos hb, ih.mp hcs]

theorem energy_zero_iff_sat {n : ℕ} (x : Assignment n) (F : Formula n) :
    energy x F = 0 ↔ satF x F := by
  rw [energy, energyL_zero_iff]

/-- `F` is satisfiable iff some assignment satisfies it. -/
abbrev satisfiable {n : ℕ} (F : Formula n) : Prop := ∃ x : Assignment n, satF x F

theorem satisfiable_iff_energy_zero {n : ℕ} (F : Formula n) :
    satisfiable F ↔ ∃ x : Assignment n, energy x F = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (energy_zero_iff_sat x F).mpr hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (energy_zero_iff_sat x F).mp hx⟩

/-! ## Minimum energy -/

/-- The minimum energy of `F`, as the infimum of the energy values (nonempty set). -/
noncomputable def minEnergy {n : ℕ} (F : Formula n) : ℕ :=
  sInf {e : ℕ | ∃ x : Assignment n, energy x F = e}

theorem minEnergy_attained {n : ℕ} (F : Formula n) :
    ∃ x : Assignment n, energy x F = minEnergy F :=
  Nat.sInf_mem ⟨energy (fun _ => false) F, ⟨fun _ => false, rfl⟩⟩

theorem minEnergy_zero_iff_satisfiable {n : ℕ} (F : Formula n) :
    minEnergy F = 0 ↔ satisfiable F := by
  obtain ⟨x, hx⟩ := minEnergy_attained F
  constructor
  · intro h
    rw [h] at hx
    exact ⟨x, (energy_zero_iff_sat x F).mp hx.symm⟩
  · rintro ⟨y, hy⟩
    have hy0 : energy y F = 0 := (energy_zero_iff_sat y F).mpr hy
    have hle : minEnergy F ≤ energy y F := Nat.sInf_le ⟨y, rfl⟩
    rw [hy0] at hle
    exact Nat.le_zero.mp hle

end SatFormal
