"""Quantum baselines: exact Grover simulation, QAOA depth-p simulation, and
continuous-variable (bosonic) encoding precision analysis.

All simulations are exact state-vector computations on small n. Scaling claims
are analytical (2^{n/2} queries for Grover, no known polynomial quantum algorithm
for SAT); we do not extrapolate beyond that.
"""
from __future__ import annotations

import itertools
import math
import time
from dataclasses import dataclass

import numpy as np

from .instances import Instance
from .qubo import energy_vector


@dataclass
class GroverResult:
    n: int
    nsol: int
    optimal_iters: int
    success_after_optimal: float
    classical_expected_queries: float
    quantum_expected_queries: float
    seconds: float


def simulate_grover(inst: Instance) -> GroverResult | None:
    if inst.n > 12:
        return None
    t0 = time.perf_counter()
    ev = energy_vector(inst)
    marked = (ev == 0).astype(np.float64)
    M = int(marked.sum())
    N = 1 << inst.n
    if M == 0:
        return GroverResult(inst.n, 0, 0, 0.0, float(N), float("nan"),
                            time.perf_counter() - t0)
    psi = np.ones(N, dtype=complex) / math.sqrt(N)
    # oracle diag
    oracle = np.where(marked > 0, -1.0, 1.0)
    s = np.ones(N, dtype=complex) / math.sqrt(N)
    r = int(math.floor(math.pi / 4 * math.sqrt(N / M)))
    state = s.copy()
    for _ in range(r):
        state = state * oracle
        mean = np.mean(state)
        state = 2 * mean - state
    success = float(np.sum(np.abs(state[marked > 0]) ** 2))
    return GroverResult(inst.n, M, r, success, N / (2 * M), r,
                        time.perf_counter() - t0)


@dataclass
class QAOAResult:
    n: int
    depth: int
    best_expectation: float
    best_gamma: float
    best_beta: float
    approx_ratio: float
    best_sample_prob: float
    evals: int
    seconds: float


def simulate_qaoa(inst: Instance, depth: int = 1, grid: int = 12) -> QAOAResult | None:
    if inst.n > 12:
        return None
    t0 = time.perf_counter()
    ev = energy_vector(inst).astype(float)
    N = 1 << inst.n
    diag = ev - ev.min()
    best = None
    evals = 0
    gammas = np.linspace(0.05, math.pi, grid)
    betas = np.linspace(0.05, math.pi / 2, grid)
    for g in gammas:
        Uc = np.exp(-1j * g * diag)
        for b in betas:
            psi = np.ones(N, dtype=complex) / math.sqrt(N)
            for _ in range(depth):
                psi = Uc * psi
                psi = np.cos(b) * psi + 1j * np.sin(b) * psi[::-1]
            evals += 1
            exp = float(np.real(np.vdot(psi, diag * psi)))
            p_best = float(np.sum(np.abs(psi[ev == ev.min()]) ** 2))
            cand = (exp, g, b, p_best)
            if best is None or exp < best[0]:
                best = cand
    exp, g, b, p_best = best
    denom = (ev.max() - ev.min()) or 1.0
    return QAOAResult(inst.n, depth, exp, float(g), float(b),
                      1.0 - exp / denom if denom else 1.0, p_best, evals,
                      time.perf_counter() - t0)


def cv_encoding_precision(n: int, epsilon: float, dynamic_range: int) -> dict:
    """Coherent-state codewords |alpha_x> with 2^n distinct messages in a disc of
    radius R. Pairwise overlap exp(-|a-b|^2/2) < epsilon requires |a-b|^2 >
    2 ln(1/eps). Packing 2^n points with that separation needs
    R >= 2^{n/2} sqrt(ln(1/eps)/2) / sqrt(pi) (volume bound). Mean photon number
    ~ R^2 grows like 2^n: exponential energy cost hides the computation."""
    sep2 = 2.0 * math.log(1.0 / epsilon)
    R = math.sqrt(2 ** n * sep2 / math.pi)
    return {
        "n_bits": n,
        "codewords": 2 ** n,
        "min_separation_sq": sep2,
        "disc_radius_lower_bound": R,
        "mean_photon_number_bound": R ** 2,
        "energy_resolution_needed": 1.0,
        "total_energy_scale": dynamic_range,
    }
