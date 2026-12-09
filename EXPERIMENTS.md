# Experiment Catalogue

> Phase II note: the full experiment catalogue including E14–E18 now lives in
> `EXPERIMENT_CATALOG.md`; this file documents the original E01–E13 catalogue.

Reproducibility: `cd /workspace/sat-transform-research` (or your clone), then

```bash
pip install numpy scipy matplotlib networkx pandas python-sat z3-solver
python3 -m sat_research.experiments            # full run (hours)
python3 -m sat_research.experiments --quick    # quick run (~10 min)
python3 -m sat_research.experiments E07 E08    # selected experiments
```

Seeds: `SEEDS = [11, 23, 37, 49, 53]` (`sat_research/experiments.py`). Every CSV row carries
`seed`, `family`, `n`, `m`, `status`, and where applicable `truth_source` and `runtime_status`.
All figures are written to `results/figures/` (Agg backend), all data to `datasets/*.csv`.

Ground truth discipline: Glucose3 + certificate verification, exhaustive enumeration cross-check
for n ≤ 22, Z3 as an independent second solver (E12).

| ID | Name | Code | Metrics recorded | Key result (quick run) | Limitations |
|----|------|------|------------------|------------------------|-------------|
| E01 | Ground truth | `experiments.py: e01_ground_truth`, `instances.py` | clauses, model, nsol, status, truth_source, ratio, runtime | full run: 118 instances across all families; all certificates verified | enumeration cross-check capped at n ≤ 22 |
| E02 | Spectra by family | `geometry.py`, `experiments.py: e02_spectra` | spectral radius, algebraic connectivity, Laplacian gap, incidence radius, max degree, modularity, signed rank, treewidth UB, triangles | spectra separate families on random instances — and see E03 | automorphisms only for n ≤ 8 |
| E03 | Spectrally matched SAT/UNSAT pairs | `instances.py` (tseitin_pair), `geometry.py: spectral_distance` | L₂ distances of primal/incidence adj+Lap spectra; signed-incidence SV distance | **bit-identical primal & incidence spectra for SAT vs UNSAT** at n=6,9,12,15,18,24 (0.0); signed SV distance ≠ 0 (1.21 → 0.40) | not an asymptotic claim |
| E04 | Landscape statistics | `qubo.py: landscape_stats` | local/global minima, basin fractions, Dijkstra barriers, degeneracy entropy, mean energy | local-min fraction 0.17–0.20 at n=6; barriers ≥ 1 exist on SAT instances | exact hypercube analysis only n ≤ 12 |
| E05 | Optimizer comparison | `qubo.py: simulated_annealing, walk_local_search` | evals, final energy, success at matched budgets | LS: 28 evals on a SAT n=8 instance; both fail (success 0, energy 1) on UNSAT | heuristic budgets fixed; no UNSAT certification power |
| E06 | Functional transformations | `transforms.py`, `experiments.py: e06_transforms` | preserves_argmin_E / preserves_argmax_f per transform per instance | 3,010 randomized checks (full run), zero violations; scale−/reflect swap min↔max as proven | codomain-only transformations; no complexity claim |
| E07 | Generating functions | `genfunc.py`, `experiments.py: e07_genfunc` | brute vs DP vs Möbius coefficients, DP peak states, seconds | treewidth-DP coefficients **exactly equal** brute force on all families (n=6,8,10); peak states 32–128 | DP cost ~2^{live+open}; Möbius columns filled only in full run |
| E08 | Fourier / Walsh–Hadamard | `fourier.py`, `experiments.py: e08_fourier` | f_F and E_F sparsity, Fourier entropy, E_max coeff | f_F sparsity 0 (UNSAT, f≡0) … 672 at n=10 (≈2^n for random) | exact WHT n ≤ 20 |
| E09 | Quantum | `quantum.py`, `experiments.py: e09_quantum` | Grover optimal iters, success, quantum vs classical queries; QAOA depth-1/2 best expectation; bosonic photon bound | Grover: r=8 → success 0.996, queries 8 vs classical 64 (√N only); QAOA ≤ SA baseline; photon number ~2^n | statevector n ≤ 12; QAOA depth ≤ 2 |
| E10 | Effective dimension | `effective_dimension.py`, `experiments.py: e10_effective_dimension` | treewidth UB, frontier width, bandwidth, BDD width, Fourier sparsity, signed rank, primal edges | BDD width 128 (n=8) → 512 (n=10) on random instances; width tracks n − treewidth | BDD computed with heuristic variable ordering only |
| E11 | Adversarial falsification | `experiments.py: e11_adversarial`, `instances.py` | per-attack metrics (dp_width, frontier, ls/sa success, nsol) | phase transition, unique-SAT, expander, XOR-chain low-treewidth UNSAT, pigeonhole all break their target method | attacks tested at small n |
| E12 | Independent verification | `experiments.py: e12_verification` | Glucose vs Z3 agreement over 30 trials; gadget identity | **30/30 agree; gadget_identity deviation 0.0** | trial count fixed at 30 in quick mode |
| E13 | Figures | `runner.py`, `experiments.py: e13_figures` | PNGs from E05, E07, E08, E10 CSVs | 4 publication-quality figures (quick run) | regenerate after full run |

## Dataset documentation

- `datasets/e01_ground_truth.csv` — one row per instance; `clauses` serialized as JSON list of
  clause literal lists (1-indexed signed ints); `model` = a verified satisfying assignment when
  SAT; `nsol` = exact solution count when enumerable; `truth_source` ∈ {exhaustive-enumeration,
  glucose+certificate}.
- `datasets/e02_spectra.csv` … `e12_verification.csv` — metric tables as listed above; empty cells
  = metric not applicable to that row (never a silently dropped failure).
- Instance families (`sat_research/instances.py:FAMILIES`): `random`, `planted`,
  `phase_transition`, `low_treewidth`, `regular`, `xor_chain` (Tseitin, parity-2 ⇒ UNSAT),
  `equivalence_chain`, `pigeonhole` (holes=3), `unique_sat_small`, `tseitin_pair` (spectrally
  matched SAT/UNSAT).

## Deliverables map (Part XIII)

1. Research report → `REPORT.md`
2. Experiment catalogue → this file
3. Python implementation → `sat_research/`
4. SAT/UNSAT datasets → `datasets/`
5. Graphs & numerical results → `results/figures/`, `datasets/`
6. Functional-transform implementation → `sat_research/transforms.py` + `lean/SatFormal/Transforms.lean`
7. Generating-function experiments → `sat_research/genfunc.py`, E07 + `lean/SatFormal/GenFunc.lean`
8. Fourier experiments → `sat_research/fourier.py`, E08 + `lean/SatFormal/Fourier.lean`
9. Quantum experiments → `sat_research/quantum.py`, E09
10. Lean formalization → `lean/`
11. Lean verification results → `STATUS.md` (verification-status section; honest: UNVERIFIED in-sandbox)
12. Unresolved theorem statements → `REPORT.md` §10–11, `UNRESOLVED.md`
13. Conjectures → `UNRESOLVED.md`
14. Failed hypotheses → `REPORT.md` §9, `UNRESOLVED.md`
15. Strongest findings → `REPORT.md` §12, `UNRESOLVED.md`
16. Next milestones → `REPORT.md` §13, `UNRESOLVED.md`
