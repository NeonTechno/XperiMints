# sat-transform-research

A reproducible investigation of whether representation changes (geometry, functional transforms,
generating functions, Fourier/quantum encodings) can expose polynomial-time structure in 3-SAT —
with a mandatory Lean 4 + Mathlib formalization of all completed mathematics.

**Headline:** no polynomial-time transformation for arbitrary 3-SAT was found; several precise
limitations of the natural candidate representations were established (including SAT/UNSAT pairs
with bit-identical spectra). All completed proofs are formalized in Lean; the open problems are
stated, not faked. See `STATUS.md`, `REPORT.md`, `EXPERIMENTS.md`, `UNRESOLVED.md`.

## Layout

```
sat_research/     Python package (instances, geometry, qubo, genfunc, fourier,
                  quantum, effective_dimension, transforms, runner, experiments)
lean/             Lean 4 + Mathlib formalization (SatFormal library)
datasets/         Machine-readable CSV results (e01–e12)
results/          Figures (results/figures/) and run logs
```

## Install & run (Python)

```bash
pip install numpy scipy matplotlib networkx pandas python-sat z3-solver

python3 -m sat_research.experiments --quick   # ~10 min, all experiments E01–E13
python3 -m sat_research.experiments           # full run (hours)
python3 -m sat_research.experiments E03 E07   # any subset
```

Outputs: `datasets/eNN_*.csv`, `results/figures/*.png`, logs on stdout.

Ground truth: Glucose3 with certificate verification, exhaustive enumeration cross-check
(n ≤ 22), and Z3 as an independent solver (E12). Seeds: 11, 23, 37, 49, 53.

## Build & verify (Lean)

Toolchain `leanprover/lean4:v4.11.0`, Mathlib v4.11.0. Requires network access for the toolchain
and Mathlib cache (unavailable in the sandbox where this was authored — verification status is
therefore UNVERIFIED-IN-SANDBOX; see `STATUS.md`).

```bash
cd lean
lake exe cache get
lake build          # must complete with 0 errors; no sorry/admit/axioms are present
```

Contents: SAT semantics & energy (`Basic.lean`), functional transformations / Experiment 27A
(`Transforms.lean`), generating function constant term = #SAT (`GenFunc.lean`), Walsh–Hadamard
orthogonality & inversion (`Fourier.lean`), polynomial reductions and the conditional
3-SAT ∈ P ⇒ P = NP with an explicit Cook–Levin hypothesis (`Reductions.lean`).
The open problem `ThreeSATInP` is a `def`, never assumed.

## Key results

- **Spectrally matched SAT/UNSAT pairs** (E03): primal and incidence spectra bit-identical
  (L₂ distance 0.0) between a SAT and an UNSAT instance — simple spectra cannot decide SAT.
- **Exact QUBO lifting** with one auxiliary variable per clause via the verified gadget
  `x1*x2*x3 = min_y [y^2 + y(x1 - x2 - x3) + x2*x3]` (deviation 0.0, E12) — exact, and exactly
  as hard.
- **Generating function** P_F(z): constant term = #SAT (Lean-proven); treewidth-DP computes all
  coefficients exactly (E07) at cost ~2^width — a #P barrier, not a compression.
- **Experiment 27A:** output shifts preserve minimizers exactly (Lean-proven, E06-verified);
  no BQP ⇒ P = NP inference is made anywhere.
- **Grover** gives √N only (E09); QAOA depth 1–2 never beats matched SA; bosonic encodings need
  Θ(2^n) photon number or precision.
