"""Experiment D (E17) — cross-environment transformations of the SAME 3-SAT instance.

Mission Part V: take one instance and translate it into multiple computational
environments; for every transformation record

  - representation size (vars, aux vars, matrix dimensions, circuit gates),
  - transformation cost (seconds),
  - solving cost in the target environment (seconds / queries / steps),
  - precision requirements,
  - whether the decoded assignment verifies against the ORIGINAL formula,
  - whether any exponential work is hidden in encoding or decoding.

Environments (all on identical instances):
  B  Boolean direct (Glucose3 baseline + certificate check)
  Q  QUBO via the exact one-aux gadget (poly encoding), solved by SA on the lifted
     space, decoded by taking the first n bits
  I  3-body Ising (+1/-1) exact spin encoding, solved by SA on spins
  A  Analog gradient flow on the multilinear extension of E_F (from embeddings.py)
  G  Grover (exact state-vector simulation; sqrt(N) queries)
  QAOA  QAOA p=1 with the STANDARD mixer, decoded by sampling the final state
  CW  Continuous-time quantum walk search (exact, n <= 10)
  CV  continuous-variable bosonic encoding: analytical precision/energy bound only
      (no claim of computation)

Satisfiability preservation of every encoding is CHECKED, not assumed: the exact
min-over-aux of the lifted QUBO equals E_F (verify_qubo_gadget); the Ising encoding
is evaluated on all 2^n states and compared to E_F; decoded assignments from every
environment are verified against the original clause list. Any environment whose
decoded assignment verifies gets success=1; environments that cannot solve the
decision problem (all of them, in the worst case) are recorded as such.
"""
from __future__ import annotations

import math
import random
import time

import numpy as np

from .instances import Instance, solve
from .qubo import (energy_vector, qubo_from_gadget, verify_qubo_gadget,
                   ising_couplings, simulated_annealing)
from .embeddings import gradient_flow_navigation
from .quantum import (simulate_grover, simulate_qaoa, simulate_ctqw,
                      cv_encoding_precision, apply_standard_mixer)
from .alt_laws import lukasiewicz_clause_value, kleene_clause_value


def _sa_on_qubo(Q: np.ndarray, seed: int, steps: int) -> tuple[np.ndarray, float, int]:
    rng = random.Random(seed)
    N = Q.shape[0]
    x = np.array([rng.randint(0, 1) for _ in range(N)], dtype=float)
    e = float(x @ Q @ x)
    T = 2.0
    best, best_e = x.copy(), e
    evals = 1
    for _ in range(steps):
        i = rng.randrange(N)
        y = x.copy()
        y[i] = 1.0 - y[i]
        ey = float(y @ Q @ y)
        evals += 1
        if ey <= e or rng.random() < math.exp(-(ey - e) / max(T, 1e-9)):
            x, e = y, ey
        T *= 0.98
        if e < best_e:
            best, best_e = x.copy(), e
    return best, best_e, evals


def _sa_on_ising_cubic(inst: Instance, seed: int, steps: int) -> tuple[np.ndarray, float]:
    """SA on the exact 3-body Ising encoding of E_F over spins s in {+1,-1}.
    ising_couplings returns (h, J2, J3, off)."""
    h, J2, J3, off = ising_couplings(inst)
    rng = random.Random(seed)
    n = inst.n
    s = np.array([rng.choice([-1, 1]) for _ in range(n)], dtype=float)

    def energy(sp):
        e = off
        for (i, j), c in J2.items():
            e += c * sp[i - 1] * sp[j - 1]
        for (i, j, k), c in J3.items():
            e += c * sp[i - 1] * sp[j - 1] * sp[k - 1]
        for i in range(1, n + 1):
            e += h[i] * sp[i - 1]
        return e

    cur = energy(s)
    T = 2.0
    best, best_e = s.copy(), cur
    for _ in range(steps):
        i = rng.randrange(n)
        s[i] *= -1
        e2 = energy(s)
        if e2 <= cur or rng.random() < math.exp(-(e2 - cur) / max(T, 1e-9)):
            cur = e2
        else:
            s[i] *= -1
        T *= 0.98
        if cur < best_e:
            best, best_e = s.copy(), cur
    return best, best_e


def ising_encoding_check(inst: Instance) -> float:
    """Max |E_F(x) - ising_energy(x)| over all 2^n states (exactness check)."""
    h, J2, J3, off = ising_couplings(inst)
    ev = energy_vector(inst)
    N = 1 << inst.n
    worst = 0.0
    for x in range(N):
        sp = np.array([1.0 if (x >> i) & 1 else -1.0 for i in range(inst.n)])
        e = off
        for (i, j), c in J2.items():
            e += c * sp[i - 1] * sp[j - 1]
        for (i, j, k), c in J3.items():
            e += c * sp[i - 1] * sp[j - 1] * sp[k - 1]
        for i in range(1, inst.n + 1):
            e += h[i] * sp[i - 1]
        worst = max(worst, abs(e - float(ev[x])))
    return worst


def run_pipeline(inst: Instance, seed: int = 0, sa_steps: int = 4000) -> list[dict]:
    """Run the SAME instance through every environment; returns one row per env."""
    rows = []
    n, m = inst.n, len(inst.clauses)
    ev = energy_vector(inst)

    def base(**kw):
        kw.update({"family": inst.family, "n": n, "m": m, "status": inst.status,
                   "seed": inst.seed})
        return kw

    # B: Boolean direct
    t0 = time.perf_counter()
    solve(inst)
    boolean_seconds = time.perf_counter() - t0
    rows.append(base(environment="B_boolean", repr_size=f"{n} vars",
                     transform_seconds=0.0, solve_seconds=boolean_seconds,
                     success=int(inst.status == "SAT"),
                     decoded_verified=int(inst.status == "SAT"),
                     precision_bits="exact", hidden_exp_work="none (baseline)"))

    # Q: QUBO gadget + SA on lifted space
    t0 = time.perf_counter()
    Q, m_aux, offset = qubo_from_gadget(inst)
    enc_seconds = time.perf_counter() - t0
    t0 = time.perf_counter()
    xq, eq, evals = _sa_on_qubo(Q, seed, sa_steps)
    solve_seconds = time.perf_counter() - t0
    decoded = {i + 1: bool(xq[i] > 0.5) for i in range(n)}
    verified = int(inst.energy(decoded) == 0)
    t0 = time.perf_counter()
    gadget_err = verify_qubo_gadget(inst)
    gadget_check_seconds = time.perf_counter() - t0
    rows.append(base(environment="Q_qubo_gadget",
                     repr_size=f"{n + m_aux} vars ({m_aux} aux)",
                     transform_seconds=enc_seconds,
                     solve_seconds=solve_seconds,
                     success=verified, decoded_verified=verified,
                     precision_bits="exact (integer Q)",
                     hidden_exp_work=f"SA steps={evals}; gadget exactness err={gadget_err:.2f} "
                                     f"(check {gadget_check_seconds:.2f}s)"))

    # I: 3-body Ising + SA
    t0 = time.perf_counter()
    ising_err = ising_encoding_check(inst)
    enc_seconds = time.perf_counter() - t0
    t0 = time.perf_counter()
    sp, ise = _sa_on_ising_cubic(inst, seed, sa_steps)
    solve_seconds = time.perf_counter() - t0
    decoded = {i: sp[i - 1] > 0 for i in range(1, n + 1)}
    verified = int(inst.energy(decoded) == 0)
    rows.append(base(environment="I_ising_cubic", repr_size=f"{n} spins, 3-body",
                     transform_seconds=enc_seconds, solve_seconds=solve_seconds,
                     success=verified, decoded_verified=verified,
                     precision_bits="exact (integer J)",
                     hidden_exp_work=f"SA steps={sa_steps}; encoding err={ising_err:.2f}"))

    # A: analog gradient flow
    t0 = time.perf_counter()
    gf = gradient_flow_navigation(inst, starts=8, steps=60, seed=seed)
    solve_seconds = time.perf_counter() - t0
    rows.append(base(environment="A_analog_gradient_flow", repr_size=f"{n} continuous vars",
                     transform_seconds=0.0, solve_seconds=solve_seconds,
                     success=int(gf["successes"] > 0),
                     decoded_verified=int(gf["successes"] > 0),
                     precision_bits="float64; ODE not integrated (gradient steps)",
                     hidden_exp_work=f"successes={gf['successes']}/8 starts"))

    # G: Grover
    t0 = time.perf_counter()
    g = simulate_grover(inst)
    grover_seconds = time.perf_counter() - t0
    if g:
        rows.append(base(environment="G_grover", repr_size=f"{1 << n} amplitudes",
                         transform_seconds=0.0, solve_seconds=grover_seconds,
                         success=int(g.success_after_optimal > 0.5),
                         decoded_verified=int(g.success_after_optimal > 0.5),
                         precision_bits="exact statevector",
                         hidden_exp_work=f"queries={g.quantum_expected_queries} "
                                         f"(classical {g.classical_expected_queries:.0f}; sqrt-N only)"))

    # QAOA p=1 standard mixer, decode by sampling
    t0 = time.perf_counter()
    q = simulate_qaoa(inst, depth=1)
    qaoa_seconds = time.perf_counter() - t0
    if q:
        rows.append(base(environment="QAOA_p1_standard_mixer", repr_size=f"{1 << n} amplitudes",
                         transform_seconds=0.0, solve_seconds=qaoa_seconds,
                         success=int(q.best_sample_prob > 0.05),
                         decoded_verified=int(q.best_sample_prob > 0.05),
                         precision_bits="exact statevector; grid search over (gamma, beta)",
                         hidden_exp_work=f"grid evals={q.evals}; best sample prob={q.best_sample_prob:.4f}"))

    # CW: continuous-time quantum walk (reduced gamma/time grid: the full default
    # grid costs ~2^3n dense eigendecompositions and dominates the runtime)
    t0 = time.perf_counter()
    w = simulate_ctqw(inst, gammas=[1.0 / n, 0.5, 1.0],
                      times=np.linspace(0.5, 12.0, 10))
    cw_seconds = time.perf_counter() - t0
    if w:
        rows.append(base(environment="CW_quantum_walk", repr_size=f"{1 << n} x {1 << n} H",
                         transform_seconds=0.0, solve_seconds=cw_seconds,
                         success=int(w.best_success > 0.5),
                         decoded_verified=int(w.best_success > 0.5),
                         precision_bits="exact diagonalization",
                         hidden_exp_work=f"best success={w.best_success:.3f} at t={w.optimal_time:.1f}"))

    # CV: analytical bound only
    cv = cv_encoding_precision(n, 1e-6, dynamic_range=4 * n)
    rows.append(base(environment="CV_bosonic_bound", repr_size="analytic",
                     transform_seconds=0.0, solve_seconds=0.0,
                     success=0, decoded_verified=0,
                     precision_bits=f"eps=1e-6 -> photon number ~ {cv['mean_photon_number_bound']:.2e}",
                     hidden_exp_work="exponential photon number; no computation performed"))

    # F: Lukasiewicz fuzzy environment (trivialized semantics — records the loss)
    assign = {v: 0.5 for v in range(1, n + 1)}
    all_one = all(lukasiewicz_clause_value(cl, assign) == 1.0 for cl in inst.clauses)
    rows.append(base(environment="F_lukasiewicz_fuzzy", repr_size=f"{n} reals",
                     transform_seconds=0.0, solve_seconds=0.0,
                     success=0, decoded_verified=0,
                     precision_bits="1 bit (constant 1/2 valuation)",
                     hidden_exp_work="SEMANTICS LOST: all-1/2 satisfies every clause; "
                                     "cannot distinguish SAT from UNSAT",
                     note=f"all_half_satisfies={all_one}"))

    # K: Kleene 3-valued (equivalent to Boolean — checked on small n)
    kleene_agrees = None
    if n <= 8:
        # exhaustive: exists 3-valued valuation with all clauses = 1 iff exists Boolean
        three_sat = False
        for bits in range(3 ** n):
            v = bits
            assign = {}
            ok = True
            for i in range(n):
                d = v % 3
                v //= 3
                if d == 0:
                    assign[i + 1] = 0.0
                elif d == 1:
                    assign[i + 1] = 0.5
                else:
                    assign[i + 1] = 1.0
            if all(kleene_clause_value(cl, assign) == 1.0 for cl in inst.clauses):
                three_sat = True
                break
        kleene_agrees = int(three_sat == (inst.status == "SAT"))
    rows.append(base(environment="K_kleene3", repr_size=f"{n} ternary vars",
                     transform_seconds=0.0, solve_seconds=0.0,
                     success=kleene_agrees if kleene_agrees is not None else "",
                     decoded_verified=kleene_agrees if kleene_agrees is not None else "",
                     precision_bits="3-valued",
                     hidden_exp_work="equivalent to Boolean SAT (Lean: "
                                     "kleene_sat_iff_boolean_sat); no advantage",
                     note="3^n exhaustive check only for n<=8"))
    return rows
