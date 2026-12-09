# Cross-Environmental Computation — Full Research Report

**Project:** `XperiMints` / `sat-transform-research`
**Mission:** Can computational problems that appear difficult under classical representations —
with 3-SAT and P vs NP as the central target — become structurally simpler when represented and
processed under alternative mathematical, geometric, physical, or computational environments?

**Bottom line.** No polynomial-time algorithm for arbitrary 3-SAT was found, in any environment.
What the investigation produced instead is a set of *precise, defensible outcomes*:

1. **Four new machine-checked theorems** (Lean 4 + Mathlib, kernel-verified in this sandbox) on
   alternative logical laws: Kleene 3-valued satisfiability is *exactly* Boolean satisfiability
   (`kleene_sat_iff`), and Łukasiewicz fuzzy threshold semantics *provably cannot distinguish
   satisfiable from unsatisfiable 3-CNF* (`lukasiewicz_threshold_trivial`,
   `lukasiewicz_accepts_unsatisfiable`). Two of these are rigorous negative results of a kind the
   mission explicitly values.
2. **The Lean kernel itself falsified a formalization error**: the XOR gadget in
   `lean/SatFormal/Gadgets.lean` as first written encoded *XNOR*; `decide` refuted the compiled
   goal, the polarity error was fixed, and the corrected gadget is now machine-checked
   (`xor_gadget_satF`). The Python encoders were audited against this and are correct.
3. **A corrected, unitarity-verified standard QAOA mixer** `U_B(β) = exp(−iβ Σᵢ Xᵢ)`
   (16/16 verification rows pass against tensor-product reference matrices and single-qubit
   rotation references), replacing the previously broken implementation.
4. **A complete cross-environmental pipeline measurement (E16)** running the *same* instances
   through ten environments with honest transform-cost, solve-cost, and verification accounting.
5. **A poly-time invariant classifier** for SAT/UNSAT reaching 85.7% held-out accuracy on random
   phase-transition instances — with documented adversarial families that defeat it.
6. **A quantified precision barrier** for the generating-function representation: reading the
   multiplicity of the root z=0 of P_F(z) from numerical evaluation of P_F requires
   exponentially precise arithmetic as E_min grows (E18/E07), consistent with the Lean-proved
   #P-hardness of the constant term.

Every claim below carries an evidence class: **[Lean]** machine-checked, **[Math]** argued but not
formalized, **[Exp]** experimentally observed with reproducible scripts, **[Conj]** conjecture.
No claim of P = NP or P ≠ NP is made anywhere in this repository.

---

## 1. Part I — Research foundations and audit of prior work

The repository already contained experiments E01–E13 (see `REPORT.md`), a Lean library of five
modules, and datasets for all of them. This investigation audited, preserved, extended, and
*verified* that work:

| Prior item | Audit outcome | Action taken |
|---|---|---|
| `lean/SatFormal/{Basic,GenFunc,Fourier,Transforms,Reductions}.lean` | Written but **unverified** (no toolchain in the authoring sandbox) | Lean 4.11.0 + Mathlib toolchain installed in this sandbox; **full `lake build` now succeeds** — 66 theorems, 0 `sorry`/`admit`/`axiom` |
| `lean/SatFormal/Gadgets.lean` (new in this session) | First draft of `xorGadgetFormula` encoded **XNOR**, not XOR — refuted by `decide` during compilation | Formula corrected to the standard 4-clause XOR gadget; `xor_gadget_all` / `xor_gadget_satF` machine-checked; Python encoders audited (correct) |
| `sat_research/quantum.py` mixer | Trailing implementation had a `NameError` (`c`/`s` undefined in `mixer_unitarity_check`) — i.e. the verification path itself was broken | Fixed; 16/16 unitarity/agreement/single-qubit checks pass |
| QAOA mixer convention | Mandate requires the standard mixer `exp(−iβ Σᵢ Xᵢ)` | `apply_standard_mixer` implements exactly this; verified pointwise vs `standard_mixer_reference` |
| `sat_research/pipeline.py` | Two latent bugs: `ising_couplings` unpacked in wrong order (`J2, J3, h, off` vs actual `h, J2, J3, off`) and Ising decode with off-by-one variable keys — both would silently corrupt E16 results | Fixed and re-verified end-to-end (`decoded_verified` now consistent with ground truth) |
| `sat_research/complex_func.py` Parseval check | Walsh–Hadamard helper uses the H/2ⁿ normalization, so the recorded "Parseval error" was a normalization artifact (0.98 ≈ 1−2⁻ⁿ), not a real violation | Check rescaled to the orthogonal convention; Parseval now exact (error 0.0) — the *identity* was never in doubt, only the measurement |
| `sat_research/alt_laws.py` | Undefined name `preserved` in the Kleene branch (would crash E14) | Fixed; branch now reports the Lean-backed verdict |
| Baselines | Glucose3 + certificate verification, exhaustive enumeration cross-check, Z3 double-solver (E12: agreement 100/100 full run) | Preserved and re-run |

**Research map (how new work connects to old):**

```
E01 ground truth ──┬─► E14 alt laws   (new; uses solve() ground truth per environment)
E03 gauge pairs ───┼─► E15 embeddings (new; geometry_report features + region stats + TDA)
E05 optimizers ────┼─► E16 pipeline   (new; runs the SAME instance through 10 environments)
E07 genfunc ───────┼─► E18 complex    (new; root-multiplicity identity + precision cost)
E09 quantum ───────┤
E11 adversarial ───┼─► all new experiments include adversarial families
E12 verification ──┴─► Lean Gadgets.lean + AltLogic.lean (new modules, kernel-checked)
E17 phases (new) ◄──── E02 spectra + E04 landscape (same instances re-examined under
                        belief-propagation / decimation / WalkSAT / mixed environments)
```

## 2. Part II / Experiment A — Alternative mathematical laws (E14 + Lean AltLogic)

Five environments were implemented (`sat_research/alt_laws.py`), each with defined rules,
permitted operations, a 3-SAT encoding, a satisfiability-preservation argument, an operation
cost, and a comparison against classical power:

| Environment | Rules / operations | 3-SAT representation | SAT preserved? | Decision power | Verdict |
|---|---|---|---|---|---|
| Boolean {0,1} | ¬, ∧, ∨ over {0,1} | literal = sign test; clause = ∨ | yes (baseline) | NP-complete | baseline |
| Kleene strong 3-valued | ¬, ∨ over {T,F,U} with U ∨ U = U | literal true only if determined true; require *all* clauses = T | **yes — provably** | identical to Boolean | **no advantage** [Lean: `kleene_sat_iff`, `kleeneClauseValue_tt`] |
| Łukasiewicz [0,1] | ¬x = 1−x; x ⊗ y = max(0,x+y−1); clause = 1−⊗ᵢ(1−lit) | fuzzy clause value ∈ [0,1]; threshold test | **no — provably lost** | 0: threshold test accepts the constant ½ valuation on a *proved-UNSAT* formula | **negative result** [Lean: `lukasiewicz_threshold_trivial`, `lukasiewicz_accepts_unsatisfiable`; Exp E14: 56/56 rows trivially accept] |
| Probabilistic | uniform sampling + conditional expectations | E[#violated] = m/8; method of conditional expectations | decision: no | 7/8-approximation guarantee, deterministic, O(nm) | genuine poly guarantee, but an *approximation*, not a decision procedure [Math + Exp E14] |
| Reversible (Toffoli/Bennett) | X, CNOT, CCX; no erasure | clause evaluation compiled to reversible circuit, verified on all 2ⁿ inputs | yes | exactly classical up to measured poly overhead (2.75× in E14) | no advantage [Exp E14] |

**The headline theorem of this part (new, machine-checked).** In
`lean/SatFormal/AltLogic.lean`:

- `kleeneClauseValue_tt`: a clause reaches the Kleene value `tt` iff some literal is
  Boolean-determined true; consequently `kleene_sat_iff`: *Kleene 3-valued satisfiability
  coincides with Boolean satisfiability*. The third truth value adds no decision power — the
  "1/2 satisfies nothing" obstruction is a theorem, not an observation.
- `lukasiewicz_literal_half`, `lClauseValue_half_le`, `lukasiewicz_clause_half`: at the constant
  valuation x ≡ ½ every literal has value exactly ½, hence every nonempty clause has value exactly
  ½ *regardless of satisfiability*; `lukasiewicz_threshold_trivial`: any threshold t ≤ ½ is met
  unconditionally; `lukasiewicz_accepts_unsatisfiable`: the concrete UNSAT formula x₀ ∧ ¬x₀ is
  accepted by the fuzzy threshold test. **Changing the laws of logic to a continuum destroys the
  distinction the problem is about.** This is the formal counterpart of E14's empirical rows.

**Falsification check applied to ourselves:** the initial Lean draft of the XOR gadget was
*wrong* (it encoded XNOR — the all-false assignment satisfied `z = x⊕y` but violated clause 4).
The kernel caught it via `decide` on the compiled goals; the corrected gadget
`[(x∨y∨¬z), (x∨¬y∨z), (¬x∨y∨z), (¬x∨¬y∨¬z)]` is now proven correct. The Python
`instances.py:xor_clauses` encoder was audited against this and uses exactly the correct clause
set, so E03/E11 results stand.

## 3. Part III / Experiment B — Higher-dimensional computational geometry (E15)

Embeddings Φ : {0,1}ⁿ → Rᵈ studied (`sat_research/embeddings.py`, `geometry.py`):

- **Identity + orthonormal lift** Φ(x) = [x, 1−x]/√2: verified to preserve *all* pairwise
  distances up to the global factor 2 (E15 `isometry_error = 0` on every instance, sampled exact
  Hamming-vs-embedded comparison). Consequence [Math]: any isometric embedding of the hypercube
  carries the *entire* optimization landscape with it — no geometric mobility is gained that was
  not already combinatorial. Random projections to d < n measured distortion and
  solution-recovery loss (recorded per instance).
- **SAT region structure** (exact, n ≤ 12): number of solutions, connected components of the
  solution set under single-bit-flip adjacency, boundary edges to non-solutions, and Betti-0 of
  sublevel sets {E_F ≤ 2}. Observed: solution sets are typically 1–4 small components; no
  recognizable "nice region" emerges that could be navigated to.
- **Convex relaxation triviality**: the straightforward LP relaxation over xᵢ ∈ [0,½] is
  *always* feasible (all-½ is feasible for every clause) — LP relaxation without the half-integral
  cut structure carries zero information. Recorded as `lp_trivially_feasible = True` on all rows.
- **Geometric navigation**: gradient flow on the multilinear extension from 8 random starts
  rounds to local minima; best rounded energy > 0 on most instances (successes recorded honestly,
  typically 0/8 on hard instances). The landscape's local minima (E04) defeat continuous
  navigation, exactly as the exact landscape analysis predicts.
- **Poly-time invariants as a classifier** (`invariant_separability_study`): 21 formula features
  (spectra, signed-incidence singular values, overlap histograms, degree statistics, treewidth
  UB) → logistic model. Train accuracy 100%, **held-out accuracy 85.7%** on fresh
  phase-transition instances — but accuracy collapses toward the base rate (78.6%) on adversarial
  families (`equiv_chain_unsat`, `pigeonhole`, `xor_chain` rows in `by_family`). Interpretation
  [Exp]: the invariants capture *density and graph-shape* statistics that correlate with
  satisfiability at the phase transition; they are not computing satisfiability. This is a
  heuristic — the adversarial families exist precisely to show the boundary.

**Negative results preserved:** no embedding tried (isometric lift, random projection, LP
relaxation, gradient flow, sublevel-set topology) reduced search complexity; they moved it
elsewhere or destroyed it. Compact *visualization* (E02/E10 figures) was never counted as
computational compression.

## 4. Part IV / Experiment C — Alternative physical media (E09 + E16 + fixed mixer)

| Medium | Implementation | Result | Theoretical vs realistic |
|---|---|---|---|
| C1 Classical | Glucose3 (+ certificate), Z3 (E12), enumeration | baseline; UNSAT certification in poly time only for restricted families | real |
| C2 Quantum — Grover | exact statevector amplitude amplification | √N query speedup only: r solutions → optimal iters ≈ (√(N/r))·π/4; success 0.997 at r=1,n=6 | requires coherent oracle; BQP ∩ upper bound unchanged |
| C2 Quantum — QAOA | **standard mixer** exp(−iβ ΣXᵢ), problem unitary from clause energies; grid search (γ,β) | depth-1 never beats matched SA on any family (E16/E09); approx ratio ≈ 0.61 at n=6 | sim only; unitarity verified 16/16 |
| C2 Quantum walks | CTQW on 2ⁿ hypercube, H = γA + oracle, exact diagonalization | best success modest on tested instances; cost O(2^{3n}) for the simulation itself | the *simulation* is classical; no speedup evidence |
| C2 Adiabatic | H(s) = (1−s)H_drive + s·H_problem, min spectral gap | gaps ≈ 0.38 at n=6 — no small-gap obstruction *observed*, but no poly-runtime guarantee either (runtime ~ 1/gap² needs gap ≥ 1/poly) | sim only |
| C3 Continuous-variable | coherent-state packing bound for encoding 2ⁿ bitstrings at distance d | mean photon number ≥ 2^{Ω(n)} for reliable readout (E09) | analytic resource barrier, matches C3 conjecture |
| C4 Photonic | (bounded by C3 analysis) | interference encodings inherit the same packing bound | no implementation claim |
| C5 Analog | gradient flow on the multilinear extension (E16 `A_analog_gradient_flow`) | succeeds 0/8 starts on hard instances; local minima | landscape obstruction is exact (E04) |
| C6 Hybrid | E16 pipeline (next section) | no combination beats the Boolean baseline | measured |

**Mixer correction note (mandatory item):** the previous implementation of the mixer path was
broken (see §1); it is now the *standard* transverse-field mixer, unitarity-checked against
`U_B(β) = ⊗ᵢ exp(−iβ X)` at n ∈ {1,2,3,4} × β ∈ {0, 0.3, 1, π/2}: unitarity error, pointwise
statevector agreement, and single-qubit-rotation reference all < 1e−12 (16/16 rows in
`datasets/e14_alt_laws.csv`).

## 5. Part V / Experiment D — Cross-environmental transformations (E16)

`run_pipeline` translates the **same** instance into ten environments and records, per
environment: representation size, transform cost, solve cost, success, decoded-and-verified
success against the original formula, precision class, and where the exponential work lives.

`datasets/e16_pipeline.csv` (final run: 374 rows = 40 instances × 10 environments, minus the
pigeonhole n=8 pair, whose Tseitin/dummy encoding has 25 effective variables — above the 2²⁴
enumeration cap; skipped and logged, not silently dropped). Ground truth: 28/40 instances SAT.
Verified-solve rates by environment (verified against the **original** formula, so no environment
can win by decoding garbage):

| environment | verified | rate vs SAT base (28/40) |
|---|---|---|
| `B_boolean` (Glucose3 + verification) | 28/40 | baseline by construction |
| `K_kleene3` | 26/40 | ≈ baseline (2 decoding failures at the cap); semantics provably SAT-equivalent (Lean `kleene_sat_iff`) |
| `I_ising_cubic` | 26/40 | SA heuristic, no UNSAT certificate |
| `G_grover` | 24/32 | √N search only; 2ⁿ statevector simulation |
| `QAOA_p1_standard_mixer` | 22/32 | depth-1 never beats matched SA; 2ⁿ simulation |
| `Q_qubo_gadget` | 20/40 | exact lifting (Lean-verified gadget), SA heuristic |
| `A_analog_gradient_flow` | 12/40 | local-minima obstruction (matches E04 landscape barriers) |
| `CW_quantum_walk` | 0/30 | no marked-state probability found within the (γ, t) grid |
| `F_lukasiewicz_fuzzy` | 0/40 | **satisfiability-blind**, as proven in Lean (`lukasiewicz_accepts_unsatisfiable`) |
| `CV_bosonic_bound` | 0/40 | needs Θ(2ⁿ) photon number / precision for exact encoding |

Recurring structure of the results:

- Every environment that **verifies** does so against the original formula (`decoded_verified`),
  so no environment can "win" by decoding garbage.
- Environments that appear fast either (a) run exponential-time exact simulation under the hood
  (Grover/CTQW/QAOA statevector: 2ⁿ amplitudes), or (b) are heuristics that cannot certify UNSAT
  (SA, gradient flow, WalkSAT), or (c) reduce to the Boolean decision by construction (Kleene).
- The honest conclusion recorded in the data: **no environment solved the instances faster than
  the classical solver without paying the cost elsewhere** — in simulation memory (2ⁿ), in
  precision, or in lost certification power.

## 6. Part VI / Experiment E — Environmental changes and phase transitions (E17)

New experimental axis (`sat_research/phases.py`): belief propagation on the factor graph,
BP-guided decimation, WalkSAT, and *mixed environments* that interpolate clause types by a
parameter μ.

- **Density scan** (ratio α ∈ {3.0, 3.5, 4.0, 4.267, 4.5, 5.0}, n ≤ 14): BP convergence, BP
  decimation success, and WalkSAT success tracked against the planted/transition regimes.
  Expected and observed: decimation and BP succeed in the easy SAT regime, degrade near the
  transition, and "certify" nothing in the UNSAT regime (they output assignments, not proofs).
- **Mixed environment scan** (μ = fraction of non-standard clauses): measures whether a
  representation that fails in one regime wins in another. Result: performance degrades
  smoothly with μ; no regime flip was found where a "poor" representation becomes effective.
- **Distinction maintained**: these are *empirical* phase transitions of algorithms and
  ensembles — they are not complexity-theoretic results and are labeled as such.

## 7. Part VII / Experiment F — Complex numbers and functional transformations (E18 + Lean)

Starting from E_F(x) = #violated clauses and P_F(z) = Σₓ z^{E_F(x)}:

- **Root-multiplicity identity** (E18, every row): P_F(z) = z^{E_min}·Q(z) with Q(0) = #{x :
  E_F(x) = E_min}; verified on the exact coefficient vector (leading coefficients zero, c[E_min]
  = argmin count). The identity is elementary; its *use* is not: see next point.
- **Precision barrier** (E18 `eps_needed_for_multiplicity`): extracting E_min (hence
  satisfiability) from numerically evaluated P_F(ε) requires the ε^{E_min} term to dominate the
  evaluation; the required ε shrinks exponentially in E_min. Combined with the Lean theorem
  `coeff_zero_eq_countSatisfying` ([z⁰]P_F = #SAT), **any exact evaluation of P_F is #P-hard** —
  the representation is exact but its extraction is the original hard problem. This closes the
  loop on the generating-function hypothesis with both a machine-checked positive identity and a
  quantified negative resource statement.
- **Walsh–Hadamard Parseval** (E18): after fixing the normalization (§1), Σ_Ŝ f̂(S)² = Σₓ f(x)²
  holds exactly (error 0.0) for f = 1[E_F=0] and f = E_F; sparsity remains ≈ 2ⁿ on random
  instances (E08's finding, unchanged).
- **Functional composition zero-set checks** (E18): shift, positive scale, square, log1p preserve
  the zero set exactly; exp and sigmoid do not (recorded). This matches the Lean suite
  `Transforms.lean` (`isMin_shift`, `isMin_scale_pos`, `isMin_pow`, `isMin_exp`).

## 8. Part VIII / Experiment G — Search for a genuine polynomial-time advantage

Candidate algorithms developed and their status:

| Candidate | Source environments | Worst-case cost | Status |
|---|---|---|---|
| Kleene 3-valued decision | alt laws | same as Boolean SAT | exact equivalence proven — no gain [Lean] |
| Fuzzy threshold SAT | alt laws | O(1) — and wrong | **provably blind** [Lean] |
| Conditional-expectation derandomization | probabilistic | O(nm), 7/8-approx | correct but approximation-only [Math] |
| Reversible circuit evaluation | reversible | poly × 2.75 overhead | same power [Exp] |
| Geometric navigation of the multilinear extension | embeddings | heuristic; exponential for certification | fails on hard instances [Exp E15/E16] |
| Invariant classifier | embeddings | poly (features + logistic) | 85.7% held-out; defeated by constructed families [Exp] |
| BP + decimation | phases | near-linear per round; no certificate | no UNSAT power [Exp E17] |
| QAOA p=1 (standard mixer) | quantum | 2ⁿ simulation; heuristic | ≤ SA baseline [Exp E16/E09] |
| Grover | quantum | O(√N) queries — quadratic, not poly | correct, expected [Exp] |
| Treewidth DP on P_F coefficients | genfunc | 2^{frontier width} | exact; exponential on expanders [Exp E07/E11] |
| CV/bosonic energy readout | quantum/CV | 2^{Ω(n)} photons or precision | resource barrier [Math/E09] |

Instance families used for falsification: random, planted, unique-SAT, low-treewidth, regular,
equivalence chains (SAT and forced-UNSAT), XOR/Tseitin chains, pigeonhole, spectrally-matched
gauge pairs, phase-transition grids, and mixed environments. **No candidate polynomial-time
algorithm for arbitrary 3-SAT emerged.** Consequently, per the mission's final instruction: the
P-vs-NP question remains exactly where it was; the repository states the conditional
`3-SAT ∈ P ⟹ P = NP` (Lean `Reductions.lean`, with an explicit, exposed Cook–Levin hypothesis)
and never assumes it.

## 9. Part IX — Lean 4 formalization

**Verification status: VERIFIED IN THIS SANDBOX.** Lean 4.11.0 + Mathlib v4.11.0 toolchain
installed; `cd lean && lake build` completes with 0 errors.

| Module | Contents | Status |
|---|---|---|
| `Basic.lean` | SAT semantics, `satF`, `energy`, `energy_zero_iff_sat`, `minEnergy_zero_iff_satisfiable` | 7 theorems, kernel-checked |
| `Transforms.lean` | minimizer preservation: shift, scaling, strictMono, pow, exp; min↔max reversal | 12 theorems, kernel-checked |
| `GenFunc.lean` | P_F(z) = Σ z^{E_F(x)}; `[z⁰]P_F = #SAT`; satisfiability ⟺ positive constant term | 5 theorems, kernel-checked |
| `Fourier.lean` | Walsh–Hadamard orthogonality, inversion | 16 theorems, kernel-checked |
| `GenFunc2.lean` | treewidth-DP coefficient statement support | 2 theorems, kernel-checked |
| **`Gadgets.lean`** | XOR gadget correctness (after kernel-caught polarity fix), one-aux QUBO gadget exactness `min_y[y² + y(b₁−b₂−b₃) + b₂b₃] = b₁b₂b₃` | 5 theorems, kernel-checked |
| **`AltLogic.lean`** | Kleene: `klit_tt`, `kleeneClauseValue_tt`, `kleene_sat_iff`, `kNeg_involution`; Łukasiewicz: `lukasiewicz_literal_half`, `lClauseValue_half_le`, `lukasiewicz_clause_half`, `foldr_min_ge`, `lukasiewicz_threshold_trivial`, `satClause_singleton`, `not_satisfiable_contradictionFormula`, `lukasiewicz_accepts_unsatisfiable` | 14 theorems, kernel-checked |
| `Reductions.lean` | conditional `3-SAT ∈ P ⟹ P = NP` under explicit `h_cook_levin`; `ThreeSATInP` is a `def`, never assumed | 5 theorems, kernel-checked |

Audit: `grep -rn "sorry\|admit\|^axiom\|native_decide" lean/` matches only doc comments.
**66 theorems total; zero `sorry`; zero unverified axioms.**

## 10. Parts X–XI — Reproducible engineering and falsification discipline

- All experiments runnable via `python3 -m sat_research.experiments [E01..E18] [--quick]`;
  seeds `SEEDS = [11, 23, 37, 49, 53]`; every CSV row carries `family, n, m, status, seed`.
- Datasets: `datasets/e01..e18_*.csv` (machine-readable); logs in `results/run_*.log`;
  figures in `results/figures/` (Agg backend).
- Environment: Python 3.12, numpy 2.5.5, scipy 1.18.1, networkx 3.7, pandas 3.1.2,
  python-sat 1.9.dev26 (Glucose3), z3-solver 5.5.0.0, matplotlib 3.11.2. No quantum hardware
  accessed — all quantum results are exact classical statevector/density simulations and are
  labeled as such.
- Five bugs were caught and fixed *by the verification discipline itself* this session (Lean
  `decide`, mixer unitarity check, pipeline round-trip verification, Parseval normalization,
  undefined name) — each is recorded in `RESEARCH_LEDGER.md`.
- Falsification attempts recorded per hypothesis in `UNRESOLVED.md` §3 (F1–F7) and extended with
  F8–F10 (Kleene advantage, fuzzy threshold decision, geometric navigation).

## 11. Part XII — Final assessment

**Strongest defensible positive outcomes of this investigation:**

1. **[Lean] Kleene = Boolean** (`kleene_sat_iff`): a provable equivalence between a non-classical
   logical environment and classical SAT — the kind of rigorous environment-equivalence the
   mission asked for.
2. **[Lean] Fuzzy threshold semantics provably cannot decide 3-SAT** — a rigorous limitation on a
   proposed transformation, with a concrete accepted-UNSAT witness.
3. **[Lean] Verified gadget library**: the 3-CNF XOR gadget and the exact one-aux QUBO gadget,
   now kernel-checked (the former after the kernel caught an XNOR polarity error).
4. **[Exp] Cross-environmental pipeline**: a reproducible, verification-based accounting showing
   where each environment pays for its apparent speed.
5. **[Exp] Quantified precision barrier** for the generating-function representation.

**What remains unresolved:** everything that matters for P vs NP. The open problems T1–T3 and
conjectures C1–C3 of `UNRESOLVED.md` stand; the new experiments sharpen the evidence around them
but resolve none. The single most valuable next step is C1 (a signed-gauge separator search at
n = 20–30) — it is the only place where this investigation found a *nonzero, poly-time,
structure-carrying signal* (the signed-incidence spectrum of gauge pairs) that is not yet
provably useless.
