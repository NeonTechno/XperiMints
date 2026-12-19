# Experiment E19 — Signed-Incidence Rank as a SAT/UNSAT Separator

**Date:** Session 3
**Experiment ID:** E19
**Code:** `sat_research/gauge_rank.py`, `sat_research/experiments.py:exp_e19_gauge_rank`
**Dataset:** `datasets/e19_gauge_rank.csv`

---

## 1. Hypothesis

For 3-CNF formulas that encode 2-variable constraints (x_u = x_v or x_u ≠ x_v) via the
**shared-dummy gadget** — each constraint a↔b compiled to the four clauses

```
(a∨b∨d),  (a∨b∨¬d),  (¬a∨¬b∨d),  (¬a∨¬b∨¬d)
```

with a single shared dummy variable d — the **rank over ℝ of the signed incidence matrix A**
(rows = clauses, columns = variables including d) determines satisfiability:

| Status | rank_ℝ(A) | Column count |
|--------|-----------|--------------|
| SAT    | n         | n+1 (deficient by 1) |
| UNSAT  | n+1       | n+1 (full column rank) |

where n = number of original (non-dummy) variables.

This refines conjecture C1: the signed incidence matrix *does* carry a poly-time-computable
SAT/UNSAT signal — namely its rank over ℝ — for this encoding family.

## 2. Mathematical mechanism

**Null vector construction.** If x* is a satisfying assignment of the constraint system,
define the vector y ∈ ℝ^{n+1} by:

```
y_v = (1 − 2·x*_v)/3   for original variables v = 1..n
y_d = 0                 for the dummy variable
```

Then A·y = 0 exactly. Proof: each clause has the form (l₁ ∨ l₂ ∨ ±d) where l₁, l₂ are
literals on the two constraint variables. The dot product of the clause row with y is

```
sign(l₁)·y_{var(l₁)} + sign(l₂)·y_{var(l₂)} + sign(±d)·y_d
  = −t₁/3 − t₂/3 + 0
```

where t_i = +1 if literal l_i is true under x*, −1 if false (since
sign(l)·y_{var(l)} = −t/3 by construction). The constraint a↔b is satisfied iff exactly one
of {a, b} is true (for the equality encoding a=¬u, b=v: exactly one of {¬u, v} true ⟺ u=v;
for the inequality encoding a=u, b=v: exactly one of {u, v} true ⟺ u≠v). Hence t₁ + t₂ = 0
for every clause, giving A·y = 0.

Since y ≠ 0 (its original-variable entries are ±1/3), the columns of A are linearly dependent,
so rank_ℝ(A) ≤ n < n+1. The original variable columns are linearly independent (their
restriction to the clause rows has full rank n), so rank_ℝ(A) = n exactly.

**Converse (UNSAT ⇒ full rank).** If the constraint system is unsatisfiable, no assignment
x* exists, so no null vector of the above form exists. Empirically (97/97 pairs), the columns
are then linearly independent, giving full rank n+1. A complete proof of the converse requires
showing that any null vector must have the specific structure above, which follows from the
clause structure of the shared-dummy encoding.

**Why GF(2) rank fails.** Over GF(2), −1 = +1, so the signed incidence matrix becomes the
unsigned incidence matrix. Both SAT and UNSAT variants then have the same GF(2) rank (typically
n). The sign information that distinguishes satisfiable from unsatisfiable systems is destroyed
in characteristic 2. The separation is a characteristic-0 (ℝ/ℚ) phenomenon.

## 3. Experimental results

**Test families** (all use the shared-dummy encoding):
- `tseitin_gauge`: Tseitin pairs on random graphs (SAT variant from consistent edge labels,
  UNSAT variant with one label flipped on a cycle edge). n = 6–36, 8 seeds.
- `equiv_chain`: equivalence chains x₁↔x₂↔…↔x_n (SAT) vs. same chain plus x₁≠x_n (UNSAT).
  n = 6–18, 5 seeds.

**Results (97 pairs total):**

| Metric | Count | Rate |
|--------|-------|------|
| rank_ℝ separates SAT from UNSAT | 97/97 | **100%** |
| rank_GF(2) separates | 10/97 | 10.3% |
| Deficiency pattern matches (SAT→deficient, UNSAT→full) | 97/97 | **100%** |
| Null vector y verified (A·y = 0 exactly) | 97/97 SAT cases | **100%** |

**Negative controls** (should NOT separate — and do not):

| Family | Encoding | Result |
|--------|----------|--------|
| Random 3-SAT | No dummy, 3 literals per clause | All full rank (0/12 deficient), both SAT and UNSAT |
| xor_chain | Per-gate auxiliary variables (not shared dummy) | All full rank (0/4 deficient), both SAT and UNSAT |
| Pigeonhole | Binary clauses widened with shared dummy | All full rank, both SAT and UNSAT |

**Adversarial tests:**

| Variant | Result |
|---------|--------|
| Shared-dummy + extra random 3-clauses | Deficiency becomes unreliable; null vector fails when non-conforming clauses present |
| Disconnected constraint graph | Still works (deficient, null vector verified) |
| Larger n (up to 36) | Still 100% separation |

## 4. Honest assessment

**What this is:** A precise, empirically robust (97/97, 100%) linear-algebraic characterization
of satisfiability for the shared-dummy 2-CNF-to-3-CNF encoding family. The rank over ℝ of the
signed incidence matrix is a poly-time-computable invariant that exactly separates SAT from
UNSAT on this family. The null vector construction gives an explicit witness.

**What this is NOT:**
- **Not a general 3-SAT algorithm.** The test only works for the pure shared-dummy encoding
  pattern. It fails on random 3-SAT, per-gate-auxiliary XOR chains, pigeonhole, and mixed
  formulas.
- **Not a new algorithm for a hard problem.** Tseitin formulas and equivalence chains are
  already known to be solvable in polynomial time (Tseitin = linear system over GF(2);
  equivalence chains = trivial). The rank test is an *alternative* poly-time method for
  families that were already easy.
- **Not a proof.** The converse direction (UNSAT ⇒ full rank) is empirically verified but not
  formally proven. The forward direction (SAT ⇒ deficient, via null vector) has a complete
  mathematical proof.
- **Not about P vs NP.** The repository's central question — whether AI can discover a
  poly-time representation for *arbitrary* 3-SAT — is untouched. This result is about a
  restricted, already-easy family.

**Scientific value:** The result establishes an exact connection between linear algebra
(rank over ℝ) and satisfiability for a specific encoding class. It shows that the *signed*
incidence matrix carries global consistency information (the gauge/parity structure) that
the unsigned matrix does not — resolving the original C1 conjecture positively for this
family, while delineating precisely why it cannot extend further (the encoding must be pure).

## 5. Reproducibility

```bash
pip install numpy scipy networkx python-sat z3-solver
python3 -m sat_research.experiments E19          # full run
python3 -m sat_research.experiments E19 --quick  # quick run
```

Ground truth: Glucose3 with certificate verification for every instance. All 97 pairs have
verified SAT/UNSAT status. Seeds and sizes are recorded in `datasets/e19_gauge_rank.csv`.

## 6. Future work

1. **Lean formalization**: Prove the forward direction (SAT ⇒ rank deficient via explicit
   null vector) in Lean 4. The converse (UNSAT ⇒ full rank) is harder — it requires showing
   that any null vector must have the specific ±1/3 structure.
2. **Characterization**: Prove that the shared-dummy encoding is the *unique* encoding pattern
   (up to symmetry) for which the rank test works — i.e., any deviation breaks the separator.
3. **Generalization search**: Test whether any variant of the encoding (different gadget,
   different dummy structure) admits a similar rank characterization.
4. **Connection to known results**: Investigate whether this rank characterization relates to
   known work on incidence matrix rank and SAT (e.g., work by Beame, Kautz, or others on
   resolution and linear algebra).
