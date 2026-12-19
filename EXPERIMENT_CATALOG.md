# Experiment Catalog — Cross-Environmental Computation

Reproducibility (from a clone of this repository):

```bash
pip install numpy scipy matplotlib networkx pandas python-sat z3-solver
python3 -m sat_research.experiments            # full run (hours)
python3 -m sat_research.experiments --quick    # quick run (~15 min)
python3 -m sat_research.experiments E14 E16    # selected experiments
```

Seeds: `SEEDS = [11, 23, 37, 49, 53]` (`sat_research/experiments.py`). Every CSV row carries
`family`, `n`, `m`, `status`, `seed`; empty cells mean "metric not applicable to that row"
(never a silently dropped failure). Ground truth: Glucose3 + certificate verification, exhaustive
enumeration cross-check (n ≤ 22), Z3 as an independent solver (E12).

Lean verification (mandatory disclosure): Lean 4.11.0 + Mathlib v4.11.0; `cd lean && lake build`
completes with **0 errors in this sandbox**; 66 theorems; `sorry`/`admit`/`axiom` audit clean.

| ID | Part | Name | Code | Dataset | Key result | Status |
|----|------|------|------|---------|-----------|--------|
| E01 | I | Ground truth | `instances.py`, `experiments.py:e01` | `e01_ground_truth.csv` | certificates verified; all families baselined | complete |
| E02 | III | Spectra by family | `geometry.py` | `e02_spectra.csv` | spectra separate random families; see E03 | complete |
| E03 | III | Spectrally matched SAT/UNSAT pairs | `instances.py:tseitin_pair`, `geometry.py:spectral_distance` | `e03_gauge_pairs.csv` | bit-identical primal+incidence spectra at every tested n ≤ 24 | complete |
| E04 | III | Landscape statistics | `qubo.py:landscape_stats` | `e04_landscape.csv` | local-min fraction ≈ 0.17–0.20; barriers ≥ 1 | complete |
| E05 | IV | Optimizer comparison | `qubo.py` | `e05_optimizers.csv` | heuristics cannot certify UNSAT | complete |
| E06 | VII | Functional transformations | `transforms.py` | `e06_transforms.csv` | argmin sets preserved exactly under shift/scale/monotone | complete |
| E07 | VII | Generating functions | `genfunc.py` | `e07_genfunc.csv` | treewidth-DP = brute force exactly; #P barrier | complete |
| E08 | VII | Fourier / Walsh–Hadamard | `fourier.py` | `e08_fourier.csv` | sparsity ≈ 2ⁿ on random instances | complete |
| E09 | IV | Quantum (Grover/QAOA/CV) | `quantum.py` | `e09_quantum.csv` | √N only; QAOA ≤ SA; photon bound 2^{Ω(n)} | complete |
| E10 | III | Effective dimension | `effective_dimension.py` | `e10_effective_dimension.csv` | BDD width tracks n − treewidth | complete |
| E11 | VIII | Adversarial falsification | `instances.py`, `experiments.py:e11` | `e11_adversarial.csv` | each attack defeats its target method | complete |
| E12 | XI | Independent verification | `experiments.py:e12` | `e12_verification.csv` | Glucose = Z3 = enumeration; QUBO gadget deviation 0.0 | complete |
| E13 | X | Figures | `runner.py`, `experiments.py:e13` | `results/figures/` | publication figures from E05/E07/E08/E10 | complete |
| **E14** | **II** | **Alternative logical laws** | `alt_laws.py`, `quantum.py:mixer_unitarity_check`, **`lean/SatFormal/AltLogic.lean`** | `e14_alt_laws.csv` | Kleene ≡ Boolean (**Lean-proved**); Łukasiewicz threshold accepts proved-UNSAT formulas (**Lean-proved**, 56/56 empirical rows); reversible overhead 2.75×; mixer unitarity 16/16 rows pass (error < 1e−12) | complete |
| **E15** | **III** | **Embeddings, invariants, navigation, TDA** | `embeddings.py` | `e15_embeddings.csv` | isometric lift preserves all pairwise distances exactly (error 0.0); LP relaxation always trivially feasible; gradient-flow navigation fails on hard instances; 21-feature classifier: 85.7% held-out on random, collapses on adversarial families; Betti-0 of sublevel sets recorded | complete |
| **E16** | **V** | **Cross-environmental pipeline** | `pipeline.py` | `e16_pipeline.csv` | same instance through 10 environments with transform/solve/verification accounting; no environment beats the Boolean baseline without paying exponentially elsewhere | complete |
| **E17** | **VI** | **Phase transitions & mixed environments** | `phases.py` | `e17_phases.csv` | BP/decimation/WalkSAT tracked across α ∈ [3.0, 5.0] and mixing parameter μ; no regime flip found; no UNSAT certification | complete |
| **E18** | **VII** | **Complex functions & precision barriers** | `complex_func.py` | `e18_complex_func.csv` | root-multiplicity identity holds on every instance; Parseval exact (error 0.0 after normalization fix); multiplicity extraction needs exponentially small ε; exp/sigmoid do NOT preserve the zero set | complete |
| **E19** | **III** | **Signed-incidence rank separator** | `gauge_rank.py` | `e19_gauge_rank.csv` | **rank over ℝ of the signed incidence matrix separates SAT from UNSAT 97/97 (100%) on shared-dummy 2-CNF-to-3-CNF encodings** (tseitin_gauge + equiv_chain, n=6–36); GF(2) rank separates only 10/97; null vector y_v=(1−2x*_v)/3, y_dummy=0 verified 97/97; does NOT generalize to random 3-SAT, xor_chain (per-gate aux), pigeonhole, or mixed formulas | complete |

## Implementation → deliverable map

| Deliverable | Location |
|---|---|
| Research report (full) | `CROSS_ENVIRONMENTAL_COMPUTATION.md`, `REPORT.md` |
| Experiment catalogue | this file |
| Chronological ledger | `RESEARCH_LEDGER.md` |
| Strongest results | `RESULTS_SUMMARY.md` |
| Next directions | `NEXT_RESEARCH_DIRECTIONS.md` |
| Lean formalization | `lean/SatFormal/` (8 modules, 66 theorems, build verified) |
| Python implementations | `sat_research/` (16 modules) |
| Datasets | `datasets/*.csv` (e01–e18) |
| Figures & logs | `results/figures/`, `results/run_*.log` |
| Prior-art report (superseded in part) | `REPORT.md`, `STATUS.md`, `UNRESOLVED.md` |

## Environment record

- Hardware: sandbox Linux x86-64, heavily CPU-throttled (dense 256×256 `eigh` ≈ 7 s) — runtimes
  in the CSVs reflect this and are not hardware-independent claims.
- Software: Python 3.12.14; numpy 2.5.5; scipy 1.18.1; networkx 3.7; pandas 3.1.2;
  python-sat 1.9.dev26 (Glucose3); z3-solver 5.5.0.0; matplotlib 3.11.2.
- Lean: leanprover/lean4:v4.11.0, Mathlib v4.11.0 (toolchain + cache fetched into the sandbox).
- No quantum/cloud/HF hardware was accessed; every "quantum" number is an exact classical
  simulation and is labeled as such.
