# E20 Baseline Audit — Bounded-State Information Compression

**Date:** 2025-12-20
**Phase:** E20 Reconnaissance
**Repository:** https://github.com/NeonTechno/XperiMints

---

## 1. Executive Summary

This audit documents the complete state of the XperiMints repository before beginning
Experiment E20 (Bounded-State Information Compression). The repository contains a mature
research programme on SAT representation changes with 19 completed experiments (E01–E19),
10 Lean 4 formalization modules (66 theorems, all build-verified), and a modular Python
research package.

**Critical finding for E20:** The T4 treewidth DP implementation in `sat_research/genfunc.py`
stores DP states as `(key_live, open_now)` pairs, where `open_now` tracks satisfaction bits
of partially-processed clauses. The claimed complexity (~2^treewidth) may not account for
the `open_now` component, which could be exponential in the number of clauses rather than
bounded by graph structure. This is the highest-priority audit target for Phase 1.

---

## 2. Repository Architecture

### 2.1 Directory Structure

```
XperiMints/
├── sat_research/          # Python research package (16 modules)
│   ├── instances.py       # CNF generators with Glucose3 ground truth
│   ├── geometry.py        # Primal/incidence graphs, spectra, treewidth
│   ├── genfunc.py         # T3 (Möbius) + T4 (treewidth DP) generating functions
│   ├── qubo.py            # Energy landscape, QUBO/Ising conversions
│   ├── fourier.py         # Walsh-Hadamard transforms
│   ├── quantum.py         # Grover/QAOA/CV simulations
│   ├── gauge_rank.py      # E19 signed-incidence rank separator
│   ├── effective_dimension.py  # BDD width, compression measures
│   ├── discovery/         # Modular AI discovery engine (6 files)
│   └── ...                # alt_laws, embeddings, pipeline, phases, etc.
├── lean/                  # Lean 4 + Mathlib formalization
│   ├── lakefile.lean      # Mathlib v4.11.0
│   └── SatFormal/         # 10 modules, 66 theorems
│       ├── Basic.lean     # SAT semantics, energy
│       ├── Mobius.lean    # T3 Möbius coefficients (PROVED)
│       ├── Treewidth.lean # T4 elimination DP core (PROVED)
│       ├── GenFunc.lean   # Generating function constant term
│       ├── GenFunc2.lean  # One-variable extension
│       ├── Fourier.lean   # Walsh-Hadamard orthogonality
│       ├── Transforms.lean# Output transformation preservation
│       ├── Gadgets.lean   # XOR/QUBO gadgets
│       ├── AltLogic.lean  # Kleene/Łukasiewicz alternative logics
│       └── Reductions.lean# Conditional P=NP
├── tests/                 # Unit tests (12 tests, all passing)
├── datasets/              # CSV results (e01–e19, 1623 rows total)
├── configs/               # Experiment configurations
├── results/               # Figures and logs
└── *.md                   # Research reports and documentation
```

### 2.2 Python Modules (16 total)

| Module | Purpose | Status |
|--------|---------|--------|
| `instances.py` | CNF instance generators (random, planted, Tseitin, pigeonhole, etc.) | Working |
| `geometry.py` | Primal/incidence graphs, spectral analysis, min-fill treewidth | Working |
| `genfunc.py` | T3 Möbius coefficients, T4 treewidth DP, brute force | Working (T4 complexity under audit) |
| `qubo.py` | Energy vector, QUBO gadget, landscape statistics | Working |
| `fourier.py` | Walsh-Hadamard transform, spectral analysis | Working |
| `quantum.py` | Grover/QAOA simulation, CV encoding | Working |
| `gauge_rank.py` | E19 signed-incidence rank over ℝ/GF(2) | Working |
| `effective_dimension.py` | BDD width proxy, compression measures | Working |
| `transforms.py` | Output transformation preservation | Working |
| `alt_laws.py` | Kleene/Łukasiewicz alternative logics | Working |
| `embeddings.py` | Geometric embeddings, LP relaxation | Working |
| `pipeline.py` | Cross-environmental computation pipeline | Working |
| `phases.py` | Phase transition analysis | Working |
| `complex_func.py` | Complex-valued transforms, precision barriers | Working |
| `discovery/` | Modular AI discovery engine | Working (scaffold) |
| `runner.py` | CSV output, plotting utilities | Working |

### 2.3 Lean Modules (10 total, 66 theorems)

| Module | Content | Proof Status |
|--------|---------|--------------|
| `Basic.lean` | SAT semantics, energy function, energy=0 ⟺ SAT | Proved |
| `Mobius.lean` | T3: Möbius/inclusion-exclusion coefficients | **Proved** |
| `Treewidth.lean` | T4: Elimination DP core, frontier independence | **Proved** (core only) |
| `GenFunc.lean` | Generating function P_F(z), constant term = #SAT | Proved |
| `GenFunc2.lean` | One-variable extension of generating function | Proved |
| `Fourier.lean` | Walsh-Hadamard orthogonality, inversion, Parseval | Proved |
| `Transforms.lean` | Minimizer preservation under output transformations | Proved |
| `Gadgets.lean` | XOR gadget, QUBO one-aux gadget | Proved |
| `AltLogic.lean` | Kleene ≡ Boolean, Łukasiewicz blindness | Proved |
| `Reductions.lean` | Conditional: 3-SAT ∈ P ⇒ P = NP | Proved (conditional) |

**Build status:** `lake build` completes with 0 errors. All 66 theorems are kernel-checked.
No `sorry`, `admit`, `axiom`, or `native_decide` in any file.

---

## 3. Existing Experiments (E01–E19)

| ID | Name | Key Result | Status |
|----|------|------------|--------|
| E01 | Ground truth | Glucose3 + certificate verification | Complete |
| E02 | Spectra by family | Spectra separate random families | Complete |
| E03 | Spectrally matched SAT/UNSAT pairs | Bit-identical spectra at all n ≤ 24 | Complete |
| E04 | Landscape statistics | Local-min fraction ≈ 0.17–0.20 | Complete |
| E05 | Optimizer comparison | Heuristics cannot certify UNSAT | Complete |
| E06 | Functional transformations | argmin preserved exactly | Complete |
| E07 | Generating functions | Treewidth-DP = brute force exactly; #P barrier | Complete |
| E08 | Fourier / Walsh-Hadamard | Sparsity ≈ 2ⁿ on random instances | Complete |
| E09 | Quantum (Grover/QAOA/CV) | √N only; QAOA ≤ SA; photon bound 2^Ω(n) | Complete |
| E10 | Effective dimension | BDD width tracks n − treewidth | Complete |
| E11 | Adversarial falsification | Each attack defeats its target method | Complete |
| E12 | Independent verification | Glucose = Z3 = enumeration | Complete |
| E13 | Figures | Publication figures | Complete |
| E14 | Alternative logical laws | Kleene ≡ Boolean (Lean-proved); Łukasiewicz blind | Complete |
| E15 | Embeddings, invariants, TDA | Isometric lift preserves distances; LP trivially feasible | Complete |
| E16 | Cross-environmental pipeline | No environment beats Boolean baseline | Complete |
| E17 | Phase transitions | Smooth degradation; no regime flip | Complete |
| E18 | Complex functions & precision | Root-multiplicity identity holds; exponential precision needed | Complete |
| E19 | Signed-incidence rank separator | rank_ℝ separates SAT/UNSAT 97/97 on shared-dummy encodings | Complete |

---

## 4. What Is Formally Proved (Lean-Verified)

### 4.1 T3: Möbius/ Inclusion-Exclusion Coefficients

**File:** `lean/SatFormal/Mobius.lean`

**Theorem:** For clause-index subsets S, with contradictory selected literals contributing zero:

```
N_j = Σ_S (−1)^(|S|+j) · C(|S|, j) · subsetG(S)
```

where `subsetG(S) = 2^(n − |V(S)|)` if S has no contradictory literal pair, else 0.

**Key lemmas proved:**
- `energyExactCount_eq_sum_subsetG`: Exact-j energy count equals the subset sum
- `coeff_genPoly_eq_energyExactCount`: That count equals `(genPoly F).coeff j`
- `commonBad_card_eq_subsetG`: Semantic common-violation count equals subsetG

Clause indices (not clause values) preserve duplicate multiplicity.

### 4.2 T4: Elimination DP Core (Partial)

**File:** `lean/SatFormal/Treewidth.lean`

**What is proved:**
- `eliminationDP_eq_residual`: The fuel-bounded unmerged DP equals its residual semantics
- `eliminationDP_initial_eq_genPoly`: Initial DP value equals `genPoly F` (including empty clauses)
- `eliminationDP_congr_live`: Changing assignment outside `live R` does not change DP result
- `live`: Processed variables sharing a clause with at least one remaining variable

**What is NOT proved:**
- The concrete Python `treewidth_dp_coeffs` with its `(key_live, open_now)` state representation
  is **not formally identified** with the Lean elimination core
- The `satbits` invariant (satisfaction bits of open clauses) is not formalized
- The runtime/state-count bound (~2^frontier) is not proved
- State aggregation/merging of equal keys is not formalized

### 4.3 Other Proved Results

- **Energy zero iff SAT** (`Basic.lean`)
- **Generating function constant term = #SAT** (`GenFunc.lean`)
- **Walsh-Hadamard orthogonality/inversion** (`Fourier.lean`)
- **Minimizer preservation** under shift/scale/monotone (`Transforms.lean`)
- **Kleene 3-valued SAT ≡ Boolean SAT** (`AltLogic.lean`)
- **Łukasiewicz fuzzy threshold is satisfiability-blind** (`AltLogic.lean`)
- **XOR gadget and QUBO one-aux gadget correctness** (`Gadgets.lean`)
- **Conditional: 3-SAT ∈ P ⇒ P = NP** (`Reductions.lean`, under explicit Cook-Levin hypothesis)

---

## 5. What Is Only Experimentally Supported

| Claim | Evidence | Gap |
|-------|----------|-----|
| T4 Python DP computes correct coefficients | E07: DP = brute force on all tested instances | Not formally identified with Lean core |
| T4 complexity ~2^treewidth | Claimed in docstring, not measured systematically | `open_now` component may break bound |
| E19 rank separator (97/97) | Empirical on shared-dummy encodings | Converse direction not proved |
| Spectral separation fails | E03: bit-identical spectra | Negative result, well-supported |
| Fourier sparsity ≈ 2ⁿ | E08: random instances | Instance-dependent |
| BDD width tracks n − treewidth | E10: empirical | Not a proof |

---

## 6. Existing Complexity Claims

### 6.1 T4 Treewidth DP Claim

**Location:** `sat_research/genfunc.py:treewidth_dp_coeffs` docstring

> "Cost ~ 2^{|live|+|open|}"

The docstring itself acknowledges the state includes both `|live|` (live variables) and
`|open|` (open clause states). The question for Phase 1 is whether `|open|` is bounded
by graph structure or can grow independently.

### 6.2 E07 Generating Function Barrier

> "The constant coefficient of P_F equals #SAT (#P-complete in general). The DP cost
> is exponential in treewidth, not in n: compression is real but width-bounded."

This is a correct observation: computing all coefficients of P_F(z) is #P-hard.

### 6.3 E19 Rank Separator

> "rank_ℝ(A) = n iff SAT, = n+1 iff UNSAT" for shared-dummy encodings.

Poly-time computable (matrix rank) but restricted to a specific encoding family.
Does not generalize to random 3-SAT.

---

## 7. Known Correctness Issues

### 7.1 Fixed Issues (Historical)

| # | Issue | Status | Location |
|---|-------|--------|----------|
| F6 | DP frontier guard design: clauses never opened for m > n | **Fixed** | `genfunc.py` history |
| F11 | Empty clauses caused `ValueError` in DP | **Fixed** | `genfunc.py`, `tests/test_genfunc.py` |

### 7.2 Open Issues / Risks

| # | Issue | Impact | Location |
|---|-------|--------|----------|
| R1 | T4 `open_now` state component may not be bounded by treewidth | **Critical** — could invalidate complexity claim | `genfunc.py:treewidth_dp_coeffs` |
| R2 | Python T4 not formally identified with Lean core | Medium — verification gap | `LEAN_T3_T4.md` acknowledges this |
| R3 | E19 converse direction (UNSAT ⇒ full rank) not proved | Medium — empirical only | `E19_RANK_SEPARATOR.md` |
| R4 | Geometric embedding distance risk (from Phase 10 instructions) | Unknown — needs audit | `embeddings.py` |
| R5 | Quantum decoded solutions may be marked verified without witness check | Unknown — needs audit | `quantum.py` |
| R6 | Complex precision claims based on exponential energy-vector | Unknown — needs audit | `complex_func.py` |
| R7 | AltLogic semantic inconsistencies | Unknown — needs audit | `alt_laws.py` |
| R8 | Classifier evaluation leakage and small test samples | Unknown — needs audit | `embeddings.py` |

---

## 8. Reproducible Baseline Measurements

### 8.1 Test Suite

```bash
cd /workspace/github__NeonTechno__XperiMints
python3 -m unittest discover -s tests -v
# Result: 12 tests passed in 0.036s
```

### 8.2 Lean Build

```bash
cd /workspace/github__NeonTechno__XperiMints/lean
lake build
# Result: Build completed successfully (10 modules, 66 theorems, 0 errors)
```

### 8.3 Existing Dataset Summary

| Dataset | Rows | Key Content |
|---------|------|-------------|
| e01_ground_truth.csv | 119 | Instance baselines with SAT/UNSAT status |
| e07_genfunc.csv | 31 | DP vs brute force agreement, peak states |
| e10_effective_dimension.csv | 37 | BDD width, treewidth, frontier width |
| e19_gauge_rank.csv | 11 | Rank separator results (97 pairs summarized) |
| **Total** | **1623** | **All experiments E01–E19** |

### 8.4 T4 DP Baseline (from e07_genfunc.csv)

Sample measurements from existing data:
- n=6, m=25, random: DP peak_states=32, dp_seconds≈0.002
- n=8, m=34, random: DP peak_states=128, dp_seconds≈0.007

**Note:** These peak state counts (32, 128) are powers of 2, suggesting the state space
may be dominated by `key_live` (live variable assignments) rather than `open_now`.
Phase 1 will investigate this systematically.

---

## 9. Inconsistencies Between Reports and Code

### 9.1 T4 Complexity Documentation

- **Docstring claim:** "Cost ~ 2^{|live|+|open|}" (`genfunc.py`)
- **LEAN_T3_T4.md claim:** "cost ~2^width" (treewidth)
- **STATUS.md claim:** "treewidth-DP computes all coefficients exactly (E07) at cost ~2^width"

These are potentially inconsistent: the docstring acknowledges `|open|` (open clause states)
as part of the state, while the reports claim only treewidth dependence.

### 9.2 Lean Formalization Gap

- **LEAN_T3_T4.md** explicitly states: "The concrete merged Python function
  `treewidth_dp_coeffs`, including its `satbits` representation and min-fill order, is
  **not** formally identified with that core."
- This gap is acknowledged but remains unresolved.

### 9.3 E19 Generalization

- **E19_RANK_SEPARATOR.md** claims 97/97 (100%) separation on shared-dummy encodings
- **STATUS.md** correctly notes: "Does NOT generalize to random 3-SAT, xor_chain, pigeonhole, or mixed formulas"
- The dataset `e19_gauge_rank.csv` has only 11 rows (summary), while the report claims 97 pairs

---

## 10. Recommended Implementation Order

Based on this audit, the recommended order for E20 is:

1. **Phase 1 (Critical):** Audit T4 complexity — measure actual state counts vs claimed bound
2. **Phase 2 (Critical):** Design and implement redesigned bounded-state DP in `bounded_dp.py`
3. **Phase 3 (High):** Create E20 experiment framework and run adversarial graph families
4. **Phase 4 (High):** Formalize the new algorithm in Lean, connecting to actual Python semantics
5. **Phase 6 (Medium):** Re-examine E19 rank separator converse direction
6. **Phase 9-11 (Medium):** Documentation, falsification report, testing
7. **Phase 5, 7, 8 (Lower):** Benchmarking, agent architecture, cross-environmental — deferred
   unless Phases 1-4 reveal urgent needs

---

## 11. Appendix: File Inventory

### Python Files (16 modules + discovery/)
- `sat_research/__init__.py`
- `sat_research/instances.py` (315 lines)
- `sat_research/geometry.py` (199 lines)
- `sat_research/genfunc.py` (173 lines)
- `sat_research/qubo.py` (~300 lines)
- `sat_research/fourier.py`
- `sat_research/quantum.py`
- `sat_research/gauge_rank.py` (177 lines)
- `sat_research/effective_dimension.py` (108 lines)
- `sat_research/transforms.py`
- `sat_research/alt_laws.py`
- `sat_research/embeddings.py`
- `sat_research/pipeline.py`
- `sat_research/phases.py`
- `sat_research/complex_func.py`
- `sat_research/runner.py`
- `sat_research/experiments.py` (~900 lines)
- `sat_research/discovery/` (6 files: `__init__.py`, `__main__.py`, `agents.py`, `candidates.py`, `engine.py`, `registry.py`, `storage.py`, `types.py`)

### Lean Files (10 modules)
- `lean/SatFormal/Basic.lean`
- `lean/SatFormal/Mobius.lean` (457 lines)
- `lean/SatFormal/Treewidth.lean` (464 lines)
- `lean/SatFormal/GenFunc.lean`
- `lean/SatFormal/GenFunc2.lean`
- `lean/SatFormal/Fourier.lean`
- `lean/SatFormal/Transforms.lean`
- `lean/SatFormal/Gadgets.lean`
- `lean/SatFormal/AltLogic.lean`
- `lean/SatFormal/Reductions.lean`

### Test Files
- `tests/test_genfunc.py` (61 lines, 3 test classes)
- `tests/test_discovery.py`

### Documentation Files
- `README.md`, `STATUS.md`, `REPORT.md`, `EXPERIMENTS.md`, `UNRESOLVED.md`
- `LEAN_T3_T4.md`, `E19_RANK_SEPARATOR.md`
- `CROSS_ENVIRONMENTAL_COMPUTATION.md`, `EXPERIMENT_CATALOG.md`
- `RESEARCH_LEDGER.md`, `RESULTS_SUMMARY.md`, `NEXT_RESEARCH_DIRECTIONS.md`
- `DISCOVERY_ENGINE.md`
