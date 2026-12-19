# Discovery Engine — Architecture and Methodology

## Purpose and status

This package is a modular scaffold for **Experiment I, Option B**: exploring whether alternative
mathematical representations of 3-SAT can expose useful structure. It implements the Phase 1–2
agent workflow without requiring an external AI service or expensive infrastructure.

The current proposers are deterministic, seeded heuristic generators, not learned language-model
agents. The registry is intended to accept additional proposers and representation evaluators.
No candidate is treated as a theorem merely because another agent agrees with it. Every
conjecture recorded by the coordinator has `proof_status = "not_formalized"` and an explicit
finite-instance scope.

## Agent roles

| Role | Implementation | Responsibility |
|---|---|---|
| Discovery Agent | `sat_research/discovery/agents.py:DiscoveryAgent` | Proposes registered candidates and creates refined revisions. |
| Experimental Agent | `ExperimentalAgent` | Fits candidates on training instances and evaluates sanitized held-out instances. |
| Critic Agent | `CriticAgent` | Records counterexamples, evaluation errors, and limitations such as exponential contraction or lack of UNSAT certification. |
| Verification Agent | `VerificationAgent` | Independently computes expected answers by exhaustive enumeration and, for small instances, cross-checks Glucose3. |
| Research Coordinator | `ResearchCoordinator` | Runs rounds, consolidates evidence, tracks conjectures, and writes run artifacts. |

The coordinator never promotes a conjecture to a proven theorem. A conjecture is marked
`experimentally_supported` only when every evaluated held-out report is correct, `refuted` when a
counterexample is found, and `open` otherwise. These labels describe only the evaluated dataset.

## Candidate registry

`CandidateRegistry` maps a candidate `kind` to a `CandidateSpec` containing:

- a target (`sat` or `nsat`);
- a maximum supported instance size;
- an evaluator;
- an optional fitter for supervised candidates;
- resource and conjecture metadata.

The built-in registry contains two initial representation families.

### 1. Tensor-network #SAT evaluator

For each clause `c`, define a Boolean tensor `T_c` over its distinct variables by

```
T_c(bits) = 1  if clause c is satisfied by bits, and 0 otherwise.
```

The contraction of all clause tensors over shared variable axes computes

```
#SAT(F) = sum_{x in {0,1}^n} product_c T_c(x_c).
```

Variables absent from every clause contribute a factor of two each. The implementation uses
`numpy.einsum` and is checked against exhaustive enumeration in the tests.

This is an **exact but potentially exponential** representation. Tensor entries are recorded as
representation size; the `operations` field is intentionally `None` because materialized tensor
entries are not a complete contraction-work count. The candidate is capped at `n <= 10` in the
built-in registry.

### 2. Algebraic-invariant symbolic regression

For the signed clause–variable incidence matrix `A`, the evaluator computes features including
`trace(AᵀA)`, `trace((AᵀA)²)`, matrix rank, row/column sums, and clause ratio. A restricted
arithmetic expression grammar combines these features with `+`, `-`, `*`, `/`, and unary signs.
Expressions are parsed with Python's AST module and evaluated without `eval`.

The fitter searches a seeded expression pool and fits a threshold and direction using **training
labels only**. Held-out instances are sanitized before evaluation so their stored status, model,
solution count, truth source, and parameters cannot leak into the candidate. The resulting
classifier is a heuristic: it does not certify UNSAT and its held-out accuracy is not a general
SAT decision procedure.

## Workflow

1. Generate instances from the configured families with reproducible seeds.
2. Split instances into training and held-out test sets.
3. In each round, propose or refine candidates.
4. Fit supervised candidates on training instances only.
5. Evaluate sanitized held-out instances and record transformation, solve, decode, verification,
   and total timings where available.
6. Independently verify predictions and have the critic identify counterexamples and weaknesses.
7. Record a scoped conjecture and, for symbolic candidates, refine by excluding the previously
   selected expression.
8. Write structured artifacts and a SHA-256 manifest.

## Reproduce

From the repository root:

```bash
python3 -m unittest discover -s tests -v
python3 -m sat_research.discovery --config configs/discovery_engine.json
```

The default configuration writes to `results/discovery/discovery-seed11`. To choose another
location or run multiple rounds:

```bash
python3 -m sat_research.discovery \
  --config configs/discovery_engine.json \
  --output-dir /tmp/xperi-discovery \
  --run-id experiment \
  --rounds 2
```

Configuration is in `configs/discovery_engine.json`. The seed controls instance generation,
train/test splitting, and candidate proposal seeds.

## Stored artifacts

Each run directory contains:

- `config.json` — complete run configuration;
- `records.jsonl` — one JSON record per candidate run, including instances, evaluations,
  independent verifications, critiques, and conjectures;
- `conjectures.json` — scoped conjecture statements and evidence;
- `summary.json` — counts and conjecture statuses;
- `manifest.json` — SHA-256 hashes of the other artifacts.

Timings are hardware-dependent. Seeds, configuration, predictions, and verification outcomes are
the reproducible research data; runtime values should not be interpreted as hardware-independent
performance claims.

## Limitations and next extensions

- The built-in proposers are heuristic and deterministic; they are not a learned AI model.
- Tensor contraction is exact only within its small-instance cap and may require exponential time
  and memory.
- Symbolic regression is supervised and can overfit small training sets. Held-out results are
  finite-sample evidence, not a complexity result.
- Exact `#SAT` verification above the enumeration cap is unavailable; larger SAT/UNSAT checks use
  Glucose3 only for the `sat` target.
- The current scaffold does not formalize candidate correctness in Lean. Formalization should be
  a separate, independently checked step.
- Future extensions can register model-backed proposers, adversarial instance generators for the
  critic, additional algebraic representations, and Lean-verified candidate transformations.
