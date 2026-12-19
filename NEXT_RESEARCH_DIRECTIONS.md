# Next Research Directions

Ordered by expected value per unit of effort, given everything in
`CROSS_ENVIRONMENTAL_COMPUTATION.md`, `RESULTS_SUMMARY.md`, and `UNRESOLVED.md`.

## 1. The signed-gauge separator (RESOLVED for shared-dummy family — E19)

**Status: RESOLVED (positively) for the shared-dummy encoding family.** E19 established that
the rank over ℝ of the signed incidence matrix separates SAT from UNSAT 97/97 (100%) on
tseitin_gauge and equiv_chain pairs (n=6–36). The null vector y_v=(1−2x*_v)/3, y_dummy=0
is an explicit witness. GF(2) rank does NOT separate — the signal is characteristic-0 only.

**Remaining open questions:**

- **Scope characterization**: Prove that the shared-dummy encoding is the *unique* pattern
  for which the rank test works — any deviation (per-gate auxiliaries, mixed clauses) breaks
  it. This would turn the empirical finding into a classification theorem.
- **Lean formalization**: Prove the forward direction (SAT ⇒ rank deficient via explicit null
  vector) in Lean 4. The converse (UNSAT ⇒ full rank) requires showing any null vector must
  have the ±1/3 structure — significantly harder.
- **Broader generalization**: Is there ANY encoding of arbitrary 3-SAT (not just 2-variable
  constraints) for which a similar rank/invariant characterization exists? The negative
  controls (random 3-SAT, xor_chain, pigeonhole all full rank) suggest the answer is no for
  the natural encodings, but this is not proven.
- **Practical impact**: nil for P vs NP — Tseitin and equivalence chains are already in P.
  The value is theoretical (exact linear-algebraic characterization), not algorithmic.

## 2. Formalization status and remaining work [extends Part IX]

- **T3 — resolved in Lean**: the consistency-qualified Möbius/inclusion–exclusion identity is
  proved in `lean/SatFormal/Mobius.lean`; see `LEAN_T3_T4.md` for the exact statement.
- **T4 — partial**: `lean/SatFormal/Treewidth.lean` proves an unmerged elimination DP and the
  `live`-frontier independence invariant. The remaining task is to formalize the concrete Python
  merged map, its `satbits` invariant, key aggregation, and runtime bound.
- **C3 partial**: the coherent-state packing bound (E09) as a Lean theorem: a set of 2ⁿ coherent
  states with pairwise overlap ≤ δ needs mean photon number ≥ log(2ⁿ/δ²)-type statement.
  Finite-dimensional reductions may make this tractable.
- **Kleene generality**: extend `kleene_sat_iff` to a third value that is *absorbing for ∨*
  (Weak Kleene), showing the equivalence breaks — i.e. characterize exactly which three-valued
  schemes preserve satisfiability. This turns the session's equivalence theorem into a
  classification theorem.

## 3. Phase-transition classifier theory [extends E15]

The 85.7% held-out classifier is a heuristic. The honest next questions:

- Fix the evaluation protocol: many more seeds, exact confidence intervals, and an
  instance-matched null (predict the base rate) so the number means something.
- **Adversarial generalization**: for *any* proposed poly-time feature map, construct a gauge-type
  pair that the feature map cannot separate. E03's pairs already defeat all *unsigned spectral*
  features; the open question is whether signed features escape (this is C1 again — the two
  directions meet).

## 4. Decimation with certificates [extends E17]

BP decimation never certifies UNSAT. A concrete, well-posed upgrade: run decimation, and when it
finishes, *verify* the resulting full assignment and, if UNSAT was expected, attempt a resolution
or CDCL certificate on the residual formula. This yields a measured "decimation + certification"
success profile — still not a poly algorithm, but the correct experimental frame for testing
whether BP guidance ever *reduces* CDCL conflict counts on structured families.

## 5. Mixer-generality study [extends E09/E14]

With the standard mixer now verified, the natural next experiment is a controlled comparison of
mixers (standard X-mixer vs XY ring mixer vs Grover mixer) at matched depth on the same
instances, with unitarity checks for each — the previous session's broken mixer made this
comparison meaningless. Hypothesis to falsify: no depth-p ≤ 3 mixer choice beats matched SA.

## 6. Scale and precision of the P_F barrier [extends E18]

Measure `eps_needed_for_multiplicity` as a function of n on families with known E_min (XOR chains
give E_min = 1 by construction). This produces an explicit ε(n) curve — a quantitative
falsification benchmark for any future claim that "floating-point evaluation of P_F detects
satisfiability."

## 7. Engineering debt (small, worth clearing)

- Re-run the full experiment suite on unthrottled hardware; all runtime columns in the CSVs are
  hardware-contaminated.
- Figures for E14–E18 (currently only E13's four figures exist).
- Pin the Python environment (`requirements.txt` with the exact versions in
  `EXPERIMENT_CATALOG.md`) and add a GitHub Actions workflow that runs `--quick` plus
  `lake build` — the Lean build is now known-clean and cheap to keep green.

## Explicitly *not* recommended

- Further threshold/valuation semantics (Łukasiewicz-style) — provably blind [Lean, P2/N1].
- Isometric or near-isometric embedding searches — provably landscape-preserving [N3].
- Direct assault on "quantum media solve SAT faster" — the resource accounting (N7, C3) is
  consistent and repeatedly confirmed; effort belongs in the *bound* proofs (§2, C3), not in
  more simulation.
