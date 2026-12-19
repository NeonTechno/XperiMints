# Unresolved Theorems, Conjectures, Failed Hypotheses, Findings, Milestones

## 1. Unresolved theorem statements

### T1 (open — the mission question)
> There is no known polynomial-time constructible transformation T of arbitrary 3-SAT formulas
> satisfying all five compression requirements (poly-time construction, poly output size, exact
> satisfiability preservation, poly-time solution extraction, poly native resource use).

**Status:** unresolved. Evidence against (all documented in this repo): spectrally identical
SAT/UNSAT pairs (E03); expander incidence graphs with treewidth Ω(n) (E11); BDD width growth
(E10); Fourier sparsity ≈ 2^n on random instances (E08); #P-hardness of P_F evaluation (E07 + Lean
constant-term theorem).

### T2 (formalized in Lean, conditional)
> If 3-SAT ∈ P then P = NP.

`lean/SatFormal/Reductions.lean: np_subset_P_of_3SAT_in_P`, under the explicitly exposed
Cook–Levin hypothesis `h_cook_levin` (every InNP problem poly-time reduces to SAT, with size and
composition cost bounds). Cook–Levin itself is **not** formalized here.

### T3 (formalized and Lean-verified)
> For clause-index subsets `S`, with contradictory selected literals contributing zero,
> `N_j = Σ_S (−1)^(|S|+j) C(|S|, j) · subsetG(S)` computes the number of assignments violating
> exactly `j` clauses.

Proved in `lean/SatFormal/Mobius.lean` (`energyExactCount_eq_sum_subsetG` and
`coeff_genPoly_eq_energyExactCount`). Clause indices preserve duplicate multiplicity. See
`LEAN_T3_T4.md` for the precise definition of `subsetG` and the proof boundary.

### T4 (partially formalized; concrete Python map unresolved)
> The treewidth DP (`sat_research/genfunc.py: treewidth_dp_coeffs`) computes all coefficients of
> P_F(z) exactly, with cost ~2^{frontier width}.

`lean/SatFormal/Treewidth.lean` proves an unmerged elimination DP equals `genPoly` and proves
`eliminationDP_congr_live`, the frontier-independence invariant. The concrete merged Python map,
its `satbits` invariant, and its runtime bound are still **not formally identified or proved**;
their agreement remains numerical/experimental. See `LEAN_T3_T4.md`.

### T6 (proven and Lean-verified, new this session)
> Kleene strong 3-valued satisfiability coincides exactly with Boolean satisfiability: a clause
> reaches the Kleene value `tt` iff some literal is Boolean-determined true.

`lean/SatFormal/AltLogic.lean`: `kleeneClauseValue_tt`, `kleene_sat_iff`. Build verified in this
sandbox (`lake build` 0 errors).

### T7 (proven and Lean-verified, new this session)
> Łukasiewicz fuzzy threshold semantics cannot distinguish satisfiable from unsatisfiable 3-CNF:
> at the constant ½ valuation every nonempty clause has value exactly ½, so every threshold
> t ≤ ½ is met unconditionally — including on the proved-UNSAT witness x₀ ∧ ¬x₀.

`lean/SatFormal/AltLogic.lean`: `lukasiewicz_threshold_trivial`, `lukasiewicz_accepts_unsatisfiable`,
with `lukasiewicz_clause_half` / `lClauseValue_half_le`. Build verified in this sandbox.

### T5 (Lean-verified modulo build — now fully verified)
> Energy zero iff SAT; min energy zero iff satisfiable; [z⁰]P_F = #SAT; satisfiable iff [z⁰]P_F > 0;
> orthogonality and inversion of the Walsh–Hadamard basis; minimizer preservation under shift /
> positive scaling / strict monotone / power / exp, and reversal under negative scaling.

Sources: `lean/SatFormal/{Basic,GenFunc,Fourier,Transforms}.lean`. **Build executed and clean in
this sandbox** (0 errors, 66 theorems); re-run with `cd lean && lake exe cache get && lake build`.

## 2. Conjectures

### C1 (signed gauge invariant) — REFINED by E19
> No polynomial-time-computable invariant of the *signed* incidence matrix (or of any functional
> of the primal/incidence spectra) separates the Tseitin gauge pairs of E03 for all n.

Motivated by: the pairs differ in signed spectrum (L₂ distance 0.86–1.21) while all unsigned
spectra coincide. A separator, if found, would be a genuine SAT/UNSAT signal — but on this
construction it would have to extract global parity information from local sign data.

**E19 refinement (new):** The rank over ℝ of the signed incidence matrix IS such a separator
for the shared-dummy encoding family: SAT ⇒ rank = n (deficient), UNSAT ⇒ rank = n+1 (full).
Verified 97/97 pairs (tseitin_gauge + equiv_chain, n=6–36). The GF(2) rank does NOT separate
(only 10/97). The null vector y_v = (1−2·x*_v)/3, y_dummy = 0 witnesses the deficiency.
**Open:** does this rank characterization extend to any broader family of encodings, or is it
confined to the pure shared-dummy 2-CNF-to-3-CNF pattern? The conjecture as originally stated
(is there ANY poly-time invariant?) is now answered positively for this restricted family —
but the families involved (Tseitin, equivalence chains) are already in P, so the practical
impact on the P vs NP question is nil. The theoretical significance is the exact linear-algebraic
characterization of satisfiability for this encoding class.

### C2 (effective dimension)
> For every "reasonable" representation R (treewidth-frontier, BDD, Fourier support, tensor bond
> dimension over the natural variable order), random 3-SAT at ratio ≈ 4.26 has effective
> computational dimension Θ(n).

Consistent with E10/E11 measurements; far beyond current proof technology (would imply strong
size-width tradeoffs).

### C3 (bosonic resource barrier)
> Any CV/bosonic encoding that makes the 3-SAT ground energy exactly decidable to fixed error ε
> requires max(energy, precision) ≥ 2^{Ω(n)}.

Supported analytically for coherent-state packing (E09); no general theorem.

### C4 (invariant-classifier ceiling, new this session)
> The held-out accuracy of any polynomial-time-computable formula-invariant classifier on
> phase-transition instances is bounded away from 100% by a constant gap.

Motivated by E15: the 21-feature logistic classifier reaches 85.7% held-out on random
phase-transition instances but degrades toward the base rate on constructed families
(`equiv_chain_unsat`, `pigeonhole`, `xor_chain`). E03's gauge pairs already defeat all unsigned
spectral features; C4 is the quantitative generalization. Untested in general.

## 3. Failed hypotheses (preserved record)

| # | Hypothesis | How it failed | Where |
|---|-----------|----------------|-------|
| F1 | Penalty QUBO for 3-SAT is exact | lower-bound enforcement reintroduces a cubic; replaced by exact 1-aux gadget | REPORT §9, `sat_research/qubo.py` |
| F2 | Spectra distinguish SAT/UNSAT | gauge pairs with bit-identical spectra | E03 |
| F3 | Low source treewidth ⇒ easy compiled 3-SAT | XOR-chain UNSAT at low treewidth | E11 |
| F4 | Output transformations (shift/scale/monotone/nonlinear) can expose structure | argmin sets preserved exactly; zero algorithmic change | E06 + Lean Transforms |
| F5 | QAOA depth 1–2 beats matched classical SA | no winning regime found on any family | E09 |
| F6 | DP frontier guard design (conditional clause opening) | soundness bug: clauses never opened for m > n; fixed by unconditional opening | `sat_research/genfunc.py` history |
| F7 | Dijkstra saddle analysis scales | only feasible n ≤ 12 | E04 limitation |
| F8 | A third truth value (Kleene) can simplify SAT search | refuted — provably equivalent to Boolean SAT | `kleene_sat_iff` [Lean], E14 |
| F9 | Fuzzy/continuous truth values expose SAT structure via thresholds | refuted — threshold test provably satisfiability-blind; accepts proved-UNSAT formulas | `lukasiewicz_accepts_unsatisfiable` [Lean], E14 |
| F10 | Geometric navigation (gradient flow on the multilinear extension) reaches solutions | refuted on hard instances — local-minima obstruction | E15/E16 [Exp], consistent with E04 |
| F11 | DP handles empty clauses by frontier construction | `ValueError: min() iterable argument is empty`; fixed by a constant violation offset and regression tests | `sat_research/genfunc.py`, `tests/test_genfunc.py` |

## 4. Strongest promising findings

1. Exact, machine-checkable one-auxiliary-variable QUBO lifting of 3-SAT (deviation 0.0, E12).
2. Explicit spectrally-matched SAT/UNSAT pair construction (bit-identical unsigned spectra).
3. The generating-function barrier: constant term = #SAT (Lean) ⇒ any exact P_F compression is
   #P-hard to evaluate.
4. The minimizer-preservation suite + 27A fair-comparison corollary (Lean): output shifts and
   monotone maps change nothing.
5. **Kleene ≡ Boolean** and **Łukasiewicz-blindness** as machine-checked theorems — a rigorous
   environment-equivalence and a rigorous environment-limitation (`lean/SatFormal/AltLogic.lean`,
   new this session).
6. Verified experimental infrastructure: independent double-solver agreement (E12), exact
   DP/brute-force agreement (E07), the corrected unitarity-verified QAOA standard mixer (E14),
   and the cross-environmental pipeline with verification-based accounting (E16).

## 5. Next research milestones

1. Maintain Lean build verification; the current `lean/` build passes in this sandbox.
2. Complete the formal equivalence between the concrete Python frontier map and the proved Lean
   elimination core, including its `satbits` invariant and runtime bound.
3. Gauge pairs at n = 20–30; search for a signed-incidence separator (C1).
4. Exact treewidth (or tighter bounds) at n ≤ 20 to replace the min-fill UB.
5. Certified-expander Tseitin families for C2.
6. A proven lower bound for one effective-dimension measure (e.g. BDD width of pigeonhole CNFs).
