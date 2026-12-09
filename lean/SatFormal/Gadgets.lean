/-
SatFormal.Gadgets : correctness of the two cost-carrying gadgets used by the
Python experiments (Experiment D, Part V).

Proved here, fully machine-checked:

  * `xor_gadget_satF` : the standard 4-clause XOR gadget `G(x, y, z)` is
    satisfied by an assignment exactly when `z = x ⊕ y`.  This is the gadget
    that turns XOR constraints (as in the Tseitin gauge pairs of E03 and the
    XOR chains of the adversarial families) into 3-CNF clauses.

  * `qubo_gadget` : the one-auxiliary-variable QUBO penalty gadget used in E06
    is exact: for all Boolean `b1 b2 b3`,
    `min_y [y^2 + y (b1 - b2 - b3) + b2 b3] = b1·b2·b3`.
    This is the formal counterpart of `verify_qubo_gadget` in
    `sat_research/qubo.py`.
-/
import Mathlib
import SatFormal.Basic

namespace SatFormal.Gadgets

/-! ## The XOR gadget -/

/-- The standard 4-clause gadget enforcing `z = x ⊕ y` on variables
`0, 1, 2` of a 3-variable formula. -/
def xorGadgetFormula : Formula 3 where
  clauses :=
    [[(0, true), (1, true), (2, false)],
     [(0, true), (1, false), (2, true)],
     [(0, false), (1, true), (2, true)],
     [(0, false), (1, false), (2, false)]]

theorem satF_iff_forallB {n : ℕ} (x : Assignment n) (F : Formula n) :
    satF x F ↔ ∀ c ∈ F.clauses, satClauseB x c = true := by
  constructor
  · intro h c hc
    exact (satClauseB_iff x c).mpr (h c hc)
  · intro h c hc
    exact (satClauseB_iff x c).mp (h c hc)

/-- The gadget's clause list is fully satisfied iff the third bit is the XOR. -/
theorem xor_gadget_all (x : Assignment 3) :
    xorGadgetFormula.clauses.all (satClauseB x) = true ↔ x 2 = xor (x 0) (x 1) := by
  simp only [xorGadgetFormula, satClauseB, List.all_cons, List.all_nil]
  simp only [List.any_cons, List.any_nil]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp only [satLitB, h0, h1, h2, xor] <;> decide

/-- **XOR gadget correctness.**  A Boolean assignment satisfies the gadget iff
it sets the third variable to the XOR of the first two. -/
theorem xor_gadget_satF (x : Assignment 3) :
    satF x xorGadgetFormula ↔ x 2 = xor (x 0) (x 1) := by
  rw [satF_iff_forallB, ← List.all_eq_true]
  exact xor_gadget_all x

/-! ## The one-auxiliary QUBO gadget -/

/-- `quboGadget b1 b2 b3 y = y^2 + y·(b1 - b2 - b3) + b2·b3` with all Booleans
coerced to `ℤ` (`y^2 = y` for `y : Bool`, written out explicitly). -/
def quboGadget (b1 b2 b3 y : Bool) : ℤ :=
  (if y then 1 else 0) ^ 2
    + (if y then 1 else 0)
        * ((if b1 then 1 else 0) - (if b2 then 1 else 0) - (if b3 then 1 else 0))
    + (if b2 then 1 else 0) * (if b3 then 1 else 0)

/-- **QUBO gadget exactness (min form).**  For every Boolean triple the minimum
of the penalty over the auxiliary bit equals the product `b1·b2·b3`. -/
theorem qubo_gadget_min (b1 b2 b3 : Bool) :
    min (quboGadget b1 b2 b3 false) (quboGadget b1 b2 b3 true)
      = if b1 ∧ b2 ∧ b3 then (1 : ℤ) else 0 := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- **QUBO gadget exactness.**  The product `b1·b2·b3` is a lower bound for the
penalty at every auxiliary value and is attained — i.e. the gadget is an exact
penalty method, matching `verify_qubo_gadget` in `sat_research/qubo.py`. -/
theorem qubo_gadget (b1 b2 b3 : Bool) :
    (∀ y : Bool, (if b1 ∧ b2 ∧ b3 then (1 : ℤ) else 0) ≤ quboGadget b1 b2 b3 y) ∧
    (∃ y : Bool, quboGadget b1 b2 b3 y = (if b1 ∧ b2 ∧ b3 then (1 : ℤ) else 0)) := by
  have hmin := qubo_gadget_min b1 b2 b3
  refine ⟨fun y => ?_, ?_⟩
  · cases y
    · rw [← hmin]; exact min_le_left _ _
    · rw [← hmin]; exact min_le_right _ _
  · rcases min_choice (quboGadget b1 b2 b3 false) (quboGadget b1 b2 b3 true) with h | h
    · exact ⟨false, h.symm.trans hmin⟩
    · exact ⟨true, h.symm.trans hmin⟩

end SatFormal.Gadgets
