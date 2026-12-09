/-
SatFormal.Reductions : polynomial-time reductions and the conditional
P vs NP implication.

Formalization E and F of the research programme.

Because Mathlib v4.11 has no machine model, "deterministic polynomial time" is
captured by an *explicit abstract cost model*: a function
`cost : (A → Bool) → A → ℕ` assigning a step count to every Boolean decider,
and a size function `size : A → ℕ`.  Everything below is relative to these
parameters, and every assumption used is an explicit hypothesis of a theorem —
there are no `axiom` declarations, no `sorry`, and no hidden assumptions.

Proved here:
  * `InP.of_reduction` : if `PA` poly-time reduces to `PB` (many-one, with a
    poly output-size bound and the explicit composition cost hypothesis),
    and `PB ∈ P`, then `PA ∈ P`.
  * `np_subset_P_of_3SAT_in_P` : under the explicitly labelled Cook–Levin
    hypothesis (every problem in the abstract class `InNP` poly-time reduces
    to SAT), 3-SAT ∈ P implies every problem in `InNP` is in `P`.
    This is the precise formal content of "3-SAT ∈ P ⇒ P = NP" at this level
    of abstraction; Cook–Levin itself is *not* formalized here and is
    documented as an unformalized input in REPORT.md.

Stated but deliberately unproven:
  * `ThreeSATInP` : the open problem "3-SAT has a deterministic poly-time
    decider".  It is a *definition* (a proposition), not a theorem; nothing
    in this development assumes it.
-/
import Mathlib
import SatFormal.Basic

namespace SatFormal.Reductions

/-! ## Abstract complexity interface -/

/-- Many-one reduction: `f` maps `PA`-instances to `PB`-instances bijectively
on membership. -/
def IsReduction {A B : Type} (PA : A → Prop) (PB : B → Prop) (f : A → B) : Prop :=
  ∀ a, PA a ↔ PB (f a)

/-- `f : A → B` is computable in deterministic polynomial time relative to the
abstract computation-cost model `costF` (which assigns a step count to every
proposed computation of a function `A → B`) and size `sizeA`.  The bound
`c * (size a + 1) ^ k` absorbs additive constants; any polynomial bound can be
written in this form. -/
structure PolyTimeComputable {A B : Type} (sizeA : A → ℕ) (sizeB : B → ℕ)
    (costF : (A → B) → A → ℕ) (f : A → B) : Prop where
  poly : ∃ k c : ℕ, ∀ a, costF f a ≤ c * (sizeA a + 1) ^ k

/-- The problem `P` is decidable by a deterministic polynomial-time algorithm
relative to the abstract decider-cost model `cost` and size `size`.  Stated as
an existential so that it is a genuine `Prop` (Lean forbids data fields in
`Prop`-structures) while remaining a bundle of exactly the same three pieces of
data. -/
def InP (A : Type) (size : A → ℕ) (cost : (A → Bool) → A → ℕ) (P : A → Prop) : Prop :=
  ∃ decider : A → Bool, (∀ a, decider a = true ↔ P a) ∧
    ∃ k c : ℕ, ∀ a, cost decider a ≤ c * (size a + 1) ^ k

/-- Abstract placeholder for "the problem is in NP".  Deliberately opaque: it is
used only through the explicit Cook–Levin hypothesis below, never unfolded.
A verifier-based definition of NP is *not* formalized in this development;
see REPORT.md for the precise informal reading. -/
class InNP (A : Type) (size : A → ℕ) (cost : (A → Bool) → A → ℕ) (P : A → Prop) : Prop

/-! ## Elementary arithmetic helpers -/

private theorem nat_pow_le_pow_right {a m n : ℕ} (ha : 1 ≤ a) (h : m ≤ n) :
    a ^ m ≤ a ^ n :=
  pow_le_pow_right' ha h

/-! ## Closure of P under polynomial many-one reductions -/

/-- If `PA` reduces to `PB` in polynomial time — with an explicit output-size
bound and the explicit composition cost hypothesis — and `PB ∈ P`, then
`PA ∈ P`.  All four hypotheses are labelled; none is hidden. -/
theorem InP.of_reduction {A B : Type} {sizeA : A → ℕ} {sizeB : B → ℕ}
    {costA : (A → Bool) → A → ℕ} {costB : (B → Bool) → B → ℕ}
    {PA : A → Prop} {PB : B → Prop} {f : A → B}
    {costF : (A → B) → A → ℕ}
    (hred : IsReduction PA PB f)
    (hf : PolyTimeComputable sizeA sizeB costF f)
    (hsize : ∃ j d : ℕ, ∀ a, sizeB (f a) + 1 ≤ d * (sizeA a + 1) ^ j)
    (hcomp : ∀ (d : B → Bool) (a : A),
      costA (fun x => d (f x)) a ≤ costF f a + costB d (f a))
    (hPB : InP B sizeB costB PB) :
    InP A sizeA costA PA := by
  obtain ⟨d, hd1, hd2⟩ := hPB
  obtain ⟨k1, c1, hc1⟩ := hd2
  obtain ⟨k0, c0, hc0⟩ := hf.poly
  obtain ⟨j, dj, hsj⟩ := hsize
  refine ⟨fun a => d (f a), ?_, ?_⟩
  · intro a
    constructor
    · intro h
      exact (hred a).mpr ((hd1 (f a)).mp h)
    · intro h
      exact (hd1 (f a)).mpr ((hred a).mp h)
  · refine ⟨max (j * k1) k0, c0 + c1 * dj ^ k1, fun a => ?_⟩
    have h1 : costA (fun x => d (f x)) a ≤ costF f a + costB d (f a) := hcomp d a
    have h2 : costF f a ≤ c0 * (sizeA a + 1) ^ k0 := hc0 a
    have h3 : costB d (f a) ≤ c1 * (sizeB (f a) + 1) ^ k1 := hc1 (f a)
    have hX1 : 1 ≤ sizeA a + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have h4 : (sizeB (f a) + 1) ^ k1 ≤ dj ^ k1 * (sizeA a + 1) ^ (j * k1) := by
      calc (sizeB (f a) + 1) ^ k1
          ≤ (dj * (sizeA a + 1) ^ j) ^ k1 := Nat.pow_le_pow_left (hsj a) k1
        _ = dj ^ k1 * (sizeA a + 1) ^ (j * k1) := by rw [mul_pow, ← pow_mul]
    have h5 : (sizeA a + 1) ^ k0 ≤ (sizeA a + 1) ^ (max (j * k1) k0) :=
      nat_pow_le_pow_right hX1 (Nat.le_max_right _ _)
    have h6 : (sizeA a + 1) ^ (j * k1) ≤ (sizeA a + 1) ^ (max (j * k1) k0) :=
      nat_pow_le_pow_right hX1 (Nat.le_max_left _ _)
    calc costA (fun x => d (f x)) a
        ≤ costF f a + costB d (f a) := h1
      _ ≤ c0 * (sizeA a + 1) ^ k0 + c1 * (sizeB (f a) + 1) ^ k1 := add_le_add h2 h3
      _ ≤ c0 * (sizeA a + 1) ^ (max (j * k1) k0)
            + c1 * (dj ^ k1 * (sizeA a + 1) ^ (j * k1)) := by
          exact add_le_add (mul_le_mul_left' h5 c0) (mul_le_mul_left' h4 c1)
      _ ≤ (c0 + c1 * dj ^ k1) * (sizeA a + 1) ^ (max (j * k1) k0) := by
          have e1 : c1 * (dj ^ k1 * (sizeA a + 1) ^ (j * k1))
              = c1 * dj ^ k1 * (sizeA a + 1) ^ (j * k1) := by ring
          rw [e1, add_mul]
          exact add_le_add (le_refl _) (mul_le_mul_left' h6 (c1 * dj ^ k1))

/-! ## The conditional P vs NP theorem -/

/-- **Main conditional theorem** (all hypotheses explicit, nothing axiomatized).

If
  * `h3sat` : SAT (the 3-SAT decision problem, as an abstract instance type
    with predicate `SAT`) is in P, and
  * `h_cook_levin` : every problem in the abstract class `InNP` poly-time
    many-one reduces to SAT (Cook–Levin; *not* formalized in this
    development, supplied as an explicit hypothesis),
then every problem in `InNP` is in `P`.

Together with the (here unformalized) trivial containment `P ⊆ NP` for the
same class, this is the precise formal content of the statement
"3-SAT ∈ P implies P = NP" at the level of abstraction of this development.
The hypothesis `h_cook_levin` is the only input not proven here, and it is
passed as an ordinary hypothesis, not an axiom. -/
theorem np_subset_P_of_3SAT_in_P
    {T : Type} {sizeT : T → ℕ} {costT : (T → Bool) → T → ℕ} {SAT : T → Prop}
    (h3sat : InP T sizeT costT SAT)
    (h_cook_levin : ∀ (A : Type) (sizeA : A → ℕ) (costA : (A → Bool) → A → ℕ)
        (PA : A → Prop), InNP A sizeA costA PA →
        ∃ (f : A → T) (costF : (A → T) → A → ℕ), IsReduction PA SAT f ∧
          PolyTimeComputable sizeA sizeT costF f ∧
          (∃ j d : ℕ, ∀ a, sizeT (f a) + 1 ≤ d * (sizeA a + 1) ^ j) ∧
          (∀ (d : T → Bool) (a : A),
            costA (fun x => d (f x)) a ≤ costF f a + costT d (f a))) :
    ∀ (A : Type) (sizeA : A → ℕ) (costA : (A → Bool) → A → ℕ) (PA : A → Prop),
      InNP A sizeA costA PA → InP A sizeA costA PA := by
  intro A sizeA costA PA hNP
  obtain ⟨f, costF, hred, hf, hsize, hcomp⟩ := h_cook_levin A sizeA costA PA hNP
  exact InP.of_reduction hred hf hsize hcomp h3sat

/-! ## The open problem, stated -/

/-- A concrete 3-SAT decision problem: a formula together with its variable
count. -/
structure ThreeSATProblem where
  vars : ℕ
  formula : Formula vars

/-- Satisfiability predicate for `ThreeSATProblem`. -/
def ThreeSATSat (p : ThreeSATProblem) : Prop := satisfiable p.formula

/-- Variable count as the instance size. -/
def ThreeSATSize (p : ThreeSATProblem) : ℕ := p.vars

/-- **OPEN PROBLEM (statement only — deliberately unproven).**
    `ThreeSATInP size cost` asserts that 3-SAT satisfiability is decidable by a
    deterministic polynomial-time algorithm under the abstract cost model.
    No proof is known.  This is a *proposition*, not a theorem, and nothing in
    this development assumes it; any conditional result that would follow from
    it keeps it as an explicit hypothesis. -/
def ThreeSATInP (size : ThreeSATProblem → ℕ)
    (cost : (ThreeSATProblem → Bool) → ThreeSATProblem → ℕ) : Prop :=
  InP ThreeSATProblem size cost ThreeSATSat

end SatFormal.Reductions
