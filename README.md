# sat-transform-research

A reproducible investigation of whether representation changes (geometry, functional transforms,
generating functions, Fourier/quantum encodings) can expose polynomial-time structure in 3-SAT —
with a mandatory Lean 4 + Mathlib formalization of all completed mathematics.

**Headline:** no polynomial-time transformation for arbitrary 3-SAT was found; several precise
limitations of the natural candidate representations were established (including SAT/UNSAT pairs
with bit-identical spectra). All completed proofs are formalized in Lean; the open problems are
stated, not faked. See `STATUS.md`, `REPORT.md`, `EXPERIMENTS.md`, `UNRESOLVED.md`, and the
Phase II cross-environmental reports `CROSS_ENVIRONMENTAL_COMPUTATION.md`, `EXPERIMENT_CATALOG.md`,
`RESEARCH_LEDGER.md`, `RESULTS_SUMMARY.md`, `NEXT_RESEARCH_DIRECTIONS.md`.

Phase II additions (Experiments E14–E18): alternative mathematical laws (Kleene 3-valued,
Łukasiewicz fuzzy, probabilistic, reversible), geometric embeddings and invariants, a full
cross-environmental pipeline on identical instances, phase transitions, and complex/functional
transforms. Two new Lean-verified theorems: **Kleene 3-valued SAT ≡ Boolean SAT** and
**Łukasiewicz fuzzy threshold semantics is satisfiability-blind** (accepts some unsatisfiable
formulas). The Lean build was verified in-sandbox: **8 modules, 66 theorems, 0 errors,
0 sorry/admit/axiom**. The standard QAOA mixer `U_B(β) = exp(−iβ Σᵢ Xᵢ)` was corrected and
passes a 16/16 unitarity check against the single-qubit rotation reference.

## Layout

```
sat_research/     Python package (instances, geometry, qubo, genfunc, fourier,
                  quantum, effective_dimension, transforms, runner, experiments,
                  alt_laws, embeddings, pipeline, phases, complex_func, discovery)
lean/             Lean 4 + Mathlib formalization (SatFormal library:
                  8 modules, 66 theorems, verified 0-error build)
datasets/         Machine-readable CSV results (e01–e18)
results/          Figures (results/figures/) and run logs
configs/          Reproducible experiment configuration files
tests/            Unit and integration tests
```

The discovery-engine scaffold is documented in `DISCOVERY_ENGINE.md`. Run its tests and a
small end-to-end discovery round with:

```bash
python3 -m unittest discover -s tests -v
python3 -m sat_research.discovery --config configs/discovery_engine.json
```

## Install & run (Python)

```bash
pip install numpy scipy matplotlib networkx pandas python-sat z3-solver

python3 -m sat_research.experiments --quick   # ~20 min, all experiments E01–E18
python3 -m sat_research.experiments           # full run (hours)
python3 -m sat_research.experiments E03 E07   # any subset
```

Outputs: `datasets/eNN_*.csv`, `results/figures/*.png`, logs on stdout.

Ground truth: Glucose3 with certificate verification, exhaustive enumeration cross-check
(n ≤ 22), and Z3 as an independent solver (E12). Seeds: 11, 23, 37, 49, 53.

## Build & verify (Lean)

Toolchain `leanprover/lean4:v4.11.0`, Mathlib v4.11.0. The build was verified in the authoring
sandbox with `lake build`: 0 errors, 8 modules, 66 theorems, and no `sorry`/`admit`/`axiom`
(anywhere in `lean/`, checked by grep audit). See `STATUS.md` for the recorded verification log.

```bash
cd lean
lake exe cache get
lake build          # must complete with 0 errors; no sorry/admit/axioms are present
```

Contents: SAT semantics & energy (`Basic.lean`), functional transformations / Experiment 27A
(`Transforms.lean`), generating function constant term = #SAT (`GenFunc.lean`) and its
one-variable extension (`GenFunc2.lean`), Walsh–Hadamard orthogonality & inversion
(`Fourier.lean`), polynomial reductions and the conditional 3-SAT ∈ P ⇒ P = NP with an explicit
Cook–Levin hypothesis (`Reductions.lean`), clause gadgets incl. a machine-checked XOR gadget
(`Gadgets.lean`), and Kleene/Łukasiewicz alternative-logic equivalences (`AltLogic.lean`).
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
