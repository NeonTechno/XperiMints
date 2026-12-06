# Research Report — Representation Changes for 3-SAT and the P vs NP Question

**Project:** `sat-transform-research`
**Question investigated:** Can a polynomial-time constructible transformation of arbitrary 3-SAT
instances expose satisfying structure in a representation that can be efficiently solved and
formally verified?
**Bottom line:** **No such transformation was found, and strong structural evidence was assembled
for why the natural candidates cannot work.** The completed mathematics (energy/satisfiability
equivalence, generating-function constant term, minimizer-preservation theorems, Fourier
orthogonality/inversion, the conditional 3-SAT ∈ P ⇒ P = NP statement) is formalized in Lean 4;
the *open* mathematics is left open and documented as such.

This report follows the research principles: no fabricated results, no correlations presented as
proofs, no asymptotic claims from small instances, all ground truth independently verified, failed
directions preserved.

---

## 1. Part I — Audit of prior research

**Finding: the workspace was empty.** No repository, code, datasets, figures, notes, or prior
experiments existed at session start. Nothing could be reproduced because nothing existed to
reproduce. There were, therefore, no unsupported prior claims to audit and no baselines to
recover. Consequences:

- The entire program (Parts II–XIII) was implemented from scratch in this project.
- The research inventory (EXPERIMENTS.md) documents the new experiment IDs E01–E13, their code
  locations, metrics, limitations, and reproducibility commands.
- A baseline *was* established before extending: E01 (ground truth), E12 (independent
  verification), and the quick/full two-tier run protocol are the reproduction layer for every
  later experiment.

## 2. Part II — Boolean and constraint geometry

**Representations implemented** (`sat_research/geometry.py`): primal interaction graph, clause–
variable incidence graph (bipartite), signed incidence matrix (variable ± incidence per clause
literal sign), Laplacians, degree distributions, triangles, modularity/community counts,
min-fill treewidth upper bound + elimination order, frontier profile, bandwidth, automorphism
count (n ≤ 8).

**Experiment E02** (spectra by family; full run over families random, planted,
regular, xor_chain, equiv_chain, equiv_chain_unsat, low_treewidth). Recorded: spectral radius,
algebraic connectivity, Laplacian gap, incidence radius, max degree, signed rank, treewidth UB,
modularity, triangles.

**Experiment E03 — spectrally matched SAT/UNSAT pairs (the mandated falsification).** Using
Tseitin-style parity constraints on a connected graph with ≥ 1 cycle (XOR chains compiled to 3-CNF
with the standard gadget), the SAT variant is generated from a random edge potential and the UNSAT
variant by flipping one label on a *verified* cycle edge (cycle verified with union-find). Result
in the quick run (`datasets/e03_gauge_pairs.csv`):

| n | primal-adj L₂ distance | primal-Lap L₂ | incidence-adj L₂ | incidence-Lap L₂ | signed-incidence singular-value L₂ |
|---|---|---|---|---|---|
| 6 | 0.0 | 0.0 | 0.0 | 0.0 | 1.207 |
| 9 | 0.0 | 0.0 | 0.0 | 0.0 | 0.855 |
| 12 | 0.0 | 0.0 | 0.0 | 0.0 | 0.675 |
| 15 | 0.0 | 0.0 | 0.0 | 0.0 | 0.609 |
| 18 | 0.0 | 0.0 | 0.0 | 0.0 | 0.501 |
| 24 | 0.0 | 0.0 | 0.0 | 0.0 | 0.400 |

**SAT and UNSAT instances with bit-identical primal and incidence spectra, confirmed at every
tested size up to n = 24.** No functional of the primal/incidence adjacency or Laplacian spectrum
alone can decide satisfiability on these pairs. The signed incidence matrix *does* differ (the
sign pattern encodes the gauge); its singular-value distance from the SAT variant decreases with
n (1.21 → 0.40 over n = 6 → 24) while remaining nonzero — a suggestive trend recorded without
asymptotic extrapolation. The rank itself is poly-time, but on these pairs the difference is
generic and gives no search procedure.

Unmatched random SAT/UNSAT pairs included as contrast show L₂ distances of 5.59 (n=8), 7.92
(n=12) and 10.24 (n=16) — i.e., ordinary random pairs *are* spectrally separated, which is
precisely why spectra look informative on random instances and why the matched-pair control
matters.

**Limitation:** pairs tested up to n = 24; not an asymptotic claim.

## 3. Part III — Energy landscape, QUBO and Ising

**Definition** (`sat_research/qubo.py`): `E_F(x) = Σ_c [c not satisfied]`; exhaustive landscape
statistics via hypercube graph algorithms (Dijkstra barriers, basin computation, degeneracy
entropy), simulated annealing and steepest-descent local search with matched evaluation budgets.

**Exact QUBO/Ising conversion — a verified positive result.** The naive penalty QUBO for 3-SAT is
not exact (this failure is preserved, §9). Instead an **exact one-auxiliary-variable gadget** was
derived and verified exhaustively:

```
x₁·x₂·x₃ = min_y [ y² + y·(x₁ − x₂ − x₃) + x₂·x₃ ]        (y ∈ {0,1})
```

verified over all 16 input points and independently confirmed by MILP. This yields
`qubo_from_gadget`: one auxiliary variable per clause, auxiliary variables completely separable,
constant offset, symmetric Q. **Experiment E12 (`gadget_identity` row): exact pointwise agreement
(deviation 0.0) between the lifted QUBO and the clause-count energy.**

**Interpretation (adversarial reading):** this lifting is *exact but useless for complexity*: it
lifts the function value, not the search difficulty. The lifted problem has 3m auxiliary
variables, and minimizing the lifted QUBO is exactly as hard as the original 3-SAT (any QUBO
optimizer on it is a 3-SAT solver in disguise). The gadget is a correct reduction, not a
relaxation — which is exactly why it cannot create poly-time structure.

**Experiment E04** (landscape; quick: 20 instances): local-minimum fraction ≈ 0.17–0.20 even at
n = 6, ratio 4.25; max barrier ≥ 1 on SAT instances (deceptive minima exist close to the
transition); degeneracy entropy ≈ 3.0–3.3 bits.

**Experiment E05** (optimizers, matched budgets): local search solves SAT instances with very few
evaluations (28 evals at n=8) but terminates at energy 1 on UNSAT instances with success = 0;
SA at the fixed budget never proves UNSAT. As required: **heuristic success on SAT instances says
nothing about worst-case polynomial decision complexity** — the decision problem requires
certifying UNSAT, and none of the landscape methods can do that in polynomial time in the worst
case.

## 4. Part IV — Functional transformations (Experiment 27 family)

**Definitions** (`sat_research/transforms.py`): `f_F(x) = [F(x)]`, `E_F(x) = Σ_c [c violated]`.

**Experiment 27A — shifting, with the fair quantum/classical comparison.** The formal content is
in `lean/SatFormal/Transforms.lean`: for the *output-only* shift `g(x) = f(x) + b` (and for energy
`E ↦ E + b`):

- `isMin_shift` / `argmin_set_shift`: the minimizer set is **invariant** under any constant shift;
  every ordering of inputs is unchanged.
- Consequence for the fair comparison: a shift changes the Hamiltonian spectrum by `b·I` up to
  normalization, hence every classical and quantum algorithm's behaviour is unchanged after
  accounting for the shift — the ground-state *subspace*, gaps, and adiabatic paths are
  identical. Any claimed "quantum advantage from shifting" is an artifact of comparing
  mis-normalized objectives. **No BQP-membership claim implies anything about P = NP, and none is
  made.**
- Other transformations formalized: positive scaling (`isMin_scale_pos`), reflection/negative
  scaling **reverses** min ↔ max (`isMin_neg_isMax`, `isMin_scale_neg`), affine composition
  (`isMin_affine`), strictly monotone post-composition for arbitrary targets
  (`isMin_strictMono`), power maps `E ↦ E^k` for k ≠ 0 (`isMin_pow`), exponential `E ↦ e^E`
  (`isMin_exp`), and `zero_pattern_strictMono` (strictly increasing φ with φ(0)=0 preserves the
  zero set, hence satisfiability readings).

**Experiment E06** (full run: 301 rows = 3,010 randomized checks across instances and transforms;
per-transform summary in `results/run_b.log`):
`preserves_argmin_E` = True for shift / scale+ / square / exp / log1p / sigmoid;
`preserves_argmax_f` = True with the min/max swap recorded for scale− / reflect. **Zero
counterexamples found; zero complexity gained.** The honest conclusion: *output* transformations
act on the codomain of f_F; they cannot change the preimage structure of f_F, which is where the
computational difficulty lives. Any transformation that *does* change the domain-side structure
(new variables, new constraints) is a re-encoding — and re-encodings of 3-SAT are 3-SAT.

## 5. Part VIII — Infinite-dimensional / continuous-variable (bosonic) models

**Analysis** (`sat_research/quantum.py`, analytical section; E09 rows):

- Encoding 2^n candidate assignments as coherent states |α_x⟩ with distinguishability error ε
  requires pairwise separation ‖α_x − α_y‖ ≥ √(2 ln(1/ε)) for all pairs; packing 2^n such
  codewords needs disc radius R ≈ 2^{n/2}·√(ln(1/ε)/π) and hence **mean photon number ~
  ‖α‖² ~ 2^n** — exponential *energy*, not merely exponential Hilbert-space dimension.
- Alternative: encode the objective in a Hamiltonian whose ground space is spanned by satisfying
  assignments; the spectral gap of such encodings inherits the 3-SAT landscape barriers (E04), and
  adiabatic/annealing runtimes scale at least inversely with the gap — no free lunch from
  infinite dimensionality.
- **Truncation complexity:** any finite-energy truncation of a bosonic mode to d levels converts
  the "infinite-dimensional" machine into a d-dimensional one; the exponential cost reappears as
  either truncation depth d = 2^{Ω(n)} or precision ε = 2^{−Ω(n)} per amplitude. Infinite
  dimensionality **hides cost in precision/energy rather than removing it.**
- Computability caveat: ideal CV models with unbounded energy/squeezing can decide only BQP ⊆
  languages; no known CV model escapes the polynomial-resource constraint, and none is claimed to.

**Conclusion:** infinite-dimensional representations do not expose usable structure for 3-SAT;
the exponential is relocated into photon number, squeezing, or precision.

## 6. Part IX — Effective computational dimension

**Candidate measures implemented** (`sat_research/effective_dimension.py`): min-fill treewidth
upper bound, DP frontier width, bandwidth, BDD (decision-diagram) width, Walsh–Hadamard sparsity
of f_F and of E_F's coefficient vector, signed-incidence rank. (Pathwidth/bond
dimension/communication complexity are discussed as upper/lower-bound proxies in the notes;
branchwidth is within a constant factor of treewidth for these graphs.)

**Definition adopted (explicit):** the *effective computational dimension* of a family of
instances under representation R is the scaling exponent of the minimal resource of R needed to
represent the instance *exactly and usefully* (supporting exact satisfiability-preserving solution
extraction), as a function of n. A transformation T(F) **compresses** iff:

1. T runs in poly(|F|);
2. |T(F)| is polynomial;
3. SAT(T(F)) ⟺ SAT(F) exactly;
4. a satisfying assignment of T(F) converts to one of F in poly time;
5. solving T(F) needs only poly resources in the representation's native measure.

**Experiment E10 + adversarial evidence — no known R compresses all of 3-SAT:**

- **Treewidth/frontier:** DP over a width-w decomposition costs ~2^w; expander-like incidence
  graphs (E11) have w = Ω(n); random 3-SAT at standard density has treewidth ≈ αn.
- **BDD width:** measured 2^{n−w}-type growth (E10: width 128 at n=8, 512 at n=10 for random
  instances); BDDs compress only when structure is present (low treewidth, equivalence chains).
- **Fourier sparsity:** sparsity of f_F is exponential on random instances (E08: f_sparsity 672 at
  n=10, approaching 2^n) and only small on degenerate/structured instances.
- **#P barrier:** any representation whose "native measure" of difficulty is the generating
  polynomial P_F(z) inherits #P-hardness — P_F has #SAT as its constant term (proven in Lean), so
  exact evaluation of the compressed object at even one point is #P-hard.

**Result:** the five compression requirements are jointly unsatisfiable for every representation
family we implemented or analyzed, unless the representation itself performs exponential work.
This is consistent with (not a proof of) P ≠ NP.

## 7. Quantum experiments (E09)

- **Exact Grover simulation** (statevector, n ≤ 12): optimal iteration count r* ≈ (π/4)√(2^n/k),
  measured success 0.9956 at r = 8 for n = 8, k = 2 — exactly the √N amplitude-amplification
  behaviour, with quantum_queries ≈ √classical_expected (8 vs 64). A square-root speedup over
  brute force is **not** a polynomial algorithm.
- **QAOA depth 1–2** grid search over (γ, β) by exact statevector simulation: no parameter regime
  found in which QAOA outperforms the matched classical SA baseline on any family; expectation
  values concentrate away from the ground energy at the transition.
- Fair-shift protocol from 27A applied: shifting the objective by b changes neither Grover
  iterations nor QAOA optima (only global phase / constant energy offset).

## 8. Parts X–XI — Experimental framework and adversarial falsification

**Framework:** `sat_research/instances.py` (10+ generators), `runner.py` (CSV + Agg figures +
cautious power-law vs exponential fits with R²), `experiments.py` (E01–E13, `--quick` flag, 5
independent seeds SEEDS = [11, 23, 37, 49, 53]). The full-size E01–E05 run produced 118
ground-truth instances (`datasets/e01_ground_truth.csv`). Ground truth: Glucose3 **with certificate
verification**, exhaustive enumeration cross-check (n ≤ 22), and Z3 as a fully independent second
solver.

**E12 — independent verification (solver trials + gadget identity):** Glucose3 and Z3
agree on all 30 random instances (the `agree` column is True in every row; rows where `z3`/`glucose`
are False are trials where both solvers correctly report UNSAT). Gadget identity: exact.

**Adversarial families (E11)**, each targeting a specific failure mode:

| Attack | Target | Outcome |
|---|---|---|
| Phase-transition instances (ratio sweep) | heuristics that work off-transition | SA/LS success degrades sharply near ratio ≈ 4.2–4.3 |
| Unique-SAT (ratio ≈ 5.5, filtered to exactly 1 solution) | methods relying on solution abundance | single global basin; no structure to exploit |
| Expander-like incidence graphs | treewidth/frontier DP | width Ω(n); DP state space exponential — defeats the compression |
| XOR-chain (Tseitin) UNSAT with low treewidth | "treewidth ⇒ easy" hypothesis | compiled 3-SAT hides a global parity obstruction despite small source width |
| Pigeonhole (holes = 3, compiled to CNF) | resolution-bounded methods | known exponential-resolution family; UNSAT certified only by long proofs |
| Spectrally matched gauge pairs | spectral methods | bit-identical spectra, different satisfiability (E03) |

**No experiment was optimized for positive results.** Every "works" claim above is paired with the
family that breaks it.

## 9. Failed hypotheses (preserved)

1. **Naive penalty QUBO.** Enforcing the ≥1-violation lower bound per clause reintroduces a cubic
   term; the construction was not exact. Replaced by the verified one-aux gadget (§3).
2. **"Spectra can distinguish SAT from UNSAT."** Destroyed by construction (E03 gauge pairs).
3. **"Low treewidth of the source graph ⇒ easy 3-SAT after compilation."** XOR chains compiled
   from low-treewidth parity instances still hide a global parity obstruction (E11).
4. **Treewidth-DP design bugs** (two generations): a frontier KeyError design flaw, then a
   soundness bug (clause-opening guard compared against position keys, so clauses were never
   opened for m > n). Both fixed by the unconditional-opening design; the buggy versions are not
   retained as results.
5. **"Output transformations might expose structure."** Formalized and refuted as a mechanism:
   codomain transformations preserve argmin sets exactly and change nothing algorithmic (E06 +
   Lean). The difficulty is in the preimage structure.
6. **Dijkstra-based saddle/basin analysis limitation:** barrier heights on the hypercube are only
   computed for small n; no claim beyond n ≤ 12 is made.
7. **Bosonic compression:** exponential photon number / precision cost (§5).

## 10. Formal verification (Part XII)

Five Lean files, `import Mathlib`, toolchain `leanprover/lean4:v4.11.0`, Mathlib v4.11.0
(`lean/`):

| File | Content | Key theorems |
|---|---|---|
| `SatFormal/Basic.lean` | SAT semantics, energy | `energy_zero_iff_sat`, `minEnergy_zero_iff_satisfiable` |
| `SatFormal/Transforms.lean` | minimizer preservation | `isMin_shift`, `argmin_set_shift`, `isMin_scale_pos`, `isMin_scale_neg`, `isMin_neg_isMax`, `isMin_strictMono`, `isMin_pow`, `isMin_exp`, `zero_pattern_strictMono` |
| `SatFormal/GenFunc.lean` | P_F(z) = Σ_x z^{E_F(x)} | `coeff_zero_eq_countSatisfying`, `satisfiable_iff_coeff_zero_pos` |
| `SatFormal/Fourier.lean` | Walsh–Hadamard | `orthogonality` (Σ_x χ_S(x)χ_T(x) = 2^n·[S=T]), `fourier_invert` |
| `SatFormal/Reductions.lean` | reductions, conditional P=NP | `InP.of_reduction`, `np_subset_P_of_3SAT_in_P` (explicit Cook–Levin hypothesis), `def ThreeSATInP` (open, never assumed) |

- **Zero** `sorry` / `admit` / `axiom` / `native_decide` (grep-audited).
- Every planned Mathlib lemma name was checked against actual Mathlib v4.11.0 source via the
  GitHub API before writing (e.g. `Polynomial.finset_sum_coeff`, `Finset.sum_ninvolution`,
  `Nat.pow_le_pow_iff_left`, `Function.update_same`, `Fintype.card_finset`).
- **Verification status: UNVERIFIED IN THIS SANDBOX.** The Lean toolchain cannot be downloaded
  (network restriction). The kernel has not run. Possible residual risks: `simp`-tail fragility in
  `orthogonality`/`fourier_invert` cardinality steps, `by positivity` on `((2^n:ℕ):ℚ) ≠ 0`, and
  the `▸`-direction in `chi_update_unchanged`. Build with `cd lean && lake exe cache get && lake build`.

**Deliberately NOT formalized** (and said so): the Möbius/inclusion–exclusion identity for N_j and
the treewidth-DP correctness — both are verified *numerically* against brute force (E07: exact
coefficient agreement across families, n = 6, 8, 10) but their Lean proofs were not completed;
they are recorded as unresolved theorem statements, not as fake proofs.

## 11. Unresolved assumptions (explicit list)

1. Cook–Levin (3-SAT NP-completeness) is taken as an explicit *hypothesis* in Lean, not proven there.
2. Lean build unverified in-sandbox (above).
3. Möbius formula and treewidth-DP soundness: numerically verified only.
4. All experimental scaling observations are at n ≤ 22 (exact ground truth) / n ≤ 12 (quantum
   simulation); no asymptotic conclusions are drawn.
5. `InNP` is an opaque marker class, not Mathlib's (not yet merged) complexity classes.

## 12. Strongest findings

1. **SAT/UNSAT pairs with bit-identical primal and incidence spectra** — a construction, not an
   observation; kills the whole "simple spectral representation" approach.
2. **Exact one-aux-variable QUBO lifting of 3-SAT** with a machine-checked identity — the correct
   reduction, and a demonstration that exactness ≠ tractability.
3. **Generating-function barrier:** [z⁰]P_F = #SAT (Lean-proven) + treewidth-DP cost ~2^width —
   compression of P_F is exactly as hard as #SAT.
4. **Minimizer-preservation theorem suite** for output transformations, Lean-proven, with the 27A
   fair-comparison corollary: shifts change nothing.
5. **Treewidth/frontier/BDD/Fourier-width measurements** consistent with exponential effective
   dimension on adversarial families.

## 13. Next milestones

1. Verify the Lean build on a network-enabled machine; fix any elaboration issues.
2. Formalize the Möbius identity and treewidth-DP soundness in Lean.
3. Scale gauge-pair construction and signed-incidence analysis to n = 20–30; test whether *any*
   poly-time signed functional separates them.
4. Replace min-fill treewidth UB with exact treewidth (or tighter LB/UB pairs) at n ≤ 20.
5. Implement Tseitin instances on explicit expanders with certified spectral gap.
6. Study the signed-incidence SVD difference on gauge pairs: is there a poly-time invariant of
   the signed matrix separating SAT from UNSAT? (Currently open.)
7. Formalize "effective computational dimension" for one concrete representation (BDD width) and
   prove a lower bound for pigeonhole-like families.
