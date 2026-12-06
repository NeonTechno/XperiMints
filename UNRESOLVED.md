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

### T3 (numerically verified, NOT Lean-formalized)
> Möbius/inclusion–exclusion: `N_j = Σ_S (−1)^{|S|−j} C(|S|, j) · 2^{n − |V(S)|}` computes the
> number of assignments violating exactly j clauses.

Verified exactly against brute force on all quick-run families; no Lean proof written. **Do not
cite as proven.**

### T4 (numerically verified, NOT Lean-formalized)
> The treewidth DP (`sat_research/genfunc.py: treewidth_dp_coeffs`) computes all coefficients of
> P_F(z) exactly, with cost ~2^{frontier width}.

Verified exactly against brute force (E07, n = 6, 8, 10, all families). Soundness proof not
formalized. **Do not cite as proven.**

### T5 (Lean-verified modulo build)
> Energy zero iff SAT; min energy zero iff satisfiable; [z⁰]P_F = #SAT; satisfiable iff [z⁰]P_F > 0;
> orthogonality and inversion of the Walsh–Hadamard basis; minimizer preservation under shift /
> positive scaling / strict monotone / power / exp, and reversal under negative scaling.

Sources: `lean/SatFormal/{Basic,GenFunc,Fourier,Transforms}.lean`. **Build not executed in this
sandbox** (no toolchain); run `cd lean && lake exe cache get && lake build`.

## 2. Conjectures

### C1 (signed gauge invariant)
> No polynomial-time-computable invariant of the *signed* incidence matrix (or of any functional
> of the primal/incidence spectra) separates the Tseitin gauge pairs of E03 for all n.

Motivated by: the pairs differ in signed spectrum (L₂ distance 0.86–1.21) while all unsigned
spectra coincide. A separator, if found, would be a genuine SAT/UNSAT signal — but on this
construction it would have to extract global parity information from local sign data.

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

## 4. Strongest promising findings

1. Exact, machine-checkable one-auxiliary-variable QUBO lifting of 3-SAT (deviation 0.0, E12).
2. Explicit spectrally-matched SAT/UNSAT pair construction (bit-identical unsigned spectra).
3. The generating-function barrier: constant term = #SAT (Lean) ⇒ any exact P_F compression is
   #P-hard to evaluate.
4. The minimizer-preservation suite + 27A fair-comparison corollary (Lean): output shifts and
   monotone maps change nothing.
5. Verified experimental infrastructure: independent double-solver agreement (E12) and exact
   DP/brute-force agreement (E07).

## 5. Next research milestones

1. Lean build verification on a network-enabled machine; fix any elaboration issues (candidate
   fragile spots listed in REPORT §10).
2. Lean formalization of T3 (Möbius) and T4 (treewidth-DP soundness).
3. Gauge pairs at n = 20–30; search for a signed-incidence separator (C1).
4. Exact treewidth (or tighter bounds) at n ≤ 20 to replace the min-fill UB.
5. Certified-expander Tseitin families for C2.
6. A proven lower bound for one effective-dimension measure (e.g. BDD width of pigeonhole CNFs).
