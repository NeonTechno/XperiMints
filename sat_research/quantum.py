"""Quantum baselines: exact Grover simulation, QAOA depth-p simulation, continuous-time
quantum walks, adiabatic interpolation, and continuous-variable (bosonic) encoding
precision analysis.

All simulations are exact state-vector computations on small n. Scaling claims
are analytical (2^{n/2} queries for Grover, no known polynomial quantum algorithm
for SAT); we do not extrapolate beyond that.

Mixer note (corrected in this revision): the QAOA mixer is the standard
    U_B(beta) = exp(-i beta * sum_i X_i),
a product of single-qubit rotations. An earlier revision used a bit-reversal
permutation, which is NOT unitary-equivalent to the standard mixer; the QAOA rows
produced by that version are superseded. `mixer_unitarity_check` and
`standard_mixer_reference` verify the implementation against the tensor-product
reference matrix and single-qubit rotations.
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


def standard_mixer_reference(n: int, beta: float) -> np.ndarray:
    """Exact U_B(beta) = kron_i exp(-i beta X_i) as a 2^n x 2^n matrix (small n only)."""
    rx = np.array([[math.cos(beta), -1j * math.sin(beta)],
                   [-1j * math.sin(beta), math.cos(beta)]])
    U = np.array([[1.0 + 0j]])
    for _ in range(n):
        U = np.kron(U, rx)
    return U


def apply_standard_mixer(psi: np.ndarray, n: int, beta: float) -> np.ndarray:
    """Apply exp(-i beta sum_i X_i) to a statevector without building the 2^n matrix:
    rotate each qubit axis, pairing amplitudes that differ in one bit."""
    if n == 0:
        return psi.copy()
    c, s = math.cos(beta), math.sin(beta)
    tensor = psi.reshape((2,) * n)
    out = tensor.copy()
    for axis in range(n):
        a = np.take(out, 0, axis=axis)
        b = np.take(out, 1, axis=axis)
        na = c * a - 1j * s * b
        nb = c * b - 1j * s * a
        out = np.stack([na, nb], axis=axis)
    return out.reshape(-1)


def mixer_unitarity_check(n_values=(1, 2, 3, 4), betas=(0.0, 0.3, 1.0, math.pi / 2)) -> list[dict]:
    """Verify apply_standard_mixer against the tensor-product reference matrix:
    unitarity of the reference, pointwise agreement, and single-qubit rotation
    consistency. Returns rows for the verification dataset."""
    rows = []
    for n in n_values:
        for beta in betas:
            U_ref = standard_mixer_reference(n, beta)
            I = np.eye(1 << n, dtype=complex)
            unitarity_error = float(np.max(np.abs(U_ref.conj().T @ U_ref - I)))
            rng = np.random.default_rng(n * 97 + int(beta * 1000) + 7)
            psi = rng.normal(size=1 << n) + 1j * rng.normal(size=1 << n)
            psi /= np.linalg.norm(psi)
            fast = apply_standard_mixer(psi, n, beta)
            ref = U_ref @ psi
            agreement_error = float(np.max(np.abs(fast - ref)))
            # single-qubit rotation check on |00..0>: product state (c|0> - i s|1>)^n
            psi0 = np.zeros(1 << n, dtype=complex)
            psi0[0] = 1.0
            out = apply_standard_mixer(psi0, n, beta)
            cq, sq = math.cos(beta), math.sin(beta)
            q1 = np.array([cq, -1j * sq])
            ref0 = np.zeros(1 << n, dtype=complex)
            for bits in itertools.product(range(2), repeat=n):
                amp = 1.0 + 0j
                idx = 0
                for b in bits:
                    amp *= q1[b]
                    idx = (idx << 1) | b
                ref0[idx] = amp
            single_qubit_error = float(np.max(np.abs(out - ref0)))
            rows.append({
                "check": "mixer_unitarity",
                "n": n, "beta": beta,
                "unitarity_error": unitarity_error,
                "agreement_error": agreement_error,
                "single_qubit_error": single_qubit_error,
                "passed": bool(unitarity_error < 1e-12 and agreement_error < 1e-12
                               and single_qubit_error < 1e-12),
            })
    return rows


def simulate_qaoa(inst: Instance, depth: int = 1, grid: int = 12) -> QAOAResult | None:
    """Standard QAOA: U_C(gamma) = exp(-i gamma H_C) with H_C diag = E_F, followed by the
    standard mixer U_B(beta) = exp(-i beta sum_i X_i) (correct implementation)."""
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
                psi = apply_standard_mixer(psi, inst.n, b)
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


@dataclass
class CTQWResult:
    n: int
    best_gamma: float
    best_success: float
    optimal_time: float
    seconds: float


def simulate_ctqw(inst: Instance, gammas=None, times=None) -> CTQWResult | None:
    """Continuous-time quantum walk search on the 2^n hypercube with an oracle defect:
    H = gamma * A + (I - 2 P_mark), evolve |+>, measure success on marked vertices.
    Exact dense exponentiation; small n only (n <= 10)."""
    if inst.n > 10:
        return None
    t0 = time.perf_counter()
    N = 1 << inst.n
    ev = energy_vector(inst)
    marked = ev == 0
    if not marked.any():
        return CTQWResult(inst.n, 0.0, 0.0, 0.0, time.perf_counter() - t0)
    idx = np.arange(N)
    A = np.zeros((N, N), dtype=float)
    for i in range(inst.n):
        A[idx, idx ^ (1 << i)] = 1.0
    oracle = np.eye(N) - 2.0 * np.diag(marked.astype(float))
    H0 = oracle.astype(complex)
    psi0 = np.ones(N, dtype=complex) / math.sqrt(N)
    best = (0.0, 0.0, 0.0)
    for g in (gammas if gammas is not None else [0.1, 0.25, 0.5, 1.0 / inst.n, 2.0 / inst.n]):
        H = g * A.astype(complex) + H0
        w, V = np.linalg.eigh(H)
        amps = V.conj().T @ psi0
        for t in (times if times is not None else np.linspace(0.5, 12.0, 24)):
            phase = np.exp(-1j * w * t)
            psi = V @ (phase * amps)
            success = float(np.sum(np.abs(psi[marked]) ** 2))
            if success > best[1]:
                best = (g, success, t)
    return CTQWResult(inst.n, best[0], best[1], best[2], time.perf_counter() - t0)


@dataclass
class AdiabaticResult:
    n: int
    min_gap: float
    gap_s: float
    runtime_status: str
    seconds: float


def simulate_adiabatic_gap(inst: Instance, steps: int = 41) -> AdiabaticResult | None:
    """Minimum spectral gap of H(s) = (1-s) H_drive + s H_problem along the linear
    interpolation, H_drive = 0.5 * sum_i (I - X_i) (transverse-field style), on small n.
    Measures the quantity that controls adiabatic runtime; no runtime claim is made."""
    if inst.n > 8:
        return None
    t0 = time.perf_counter()
    N = 1 << inst.n
    ev = energy_vector(inst).astype(float)
    Hp = np.diag(ev - ev.min()).astype(complex)
    X = np.array([[0, 1], [1, 0]], dtype=complex)
    Hd = np.zeros((N, N), dtype=complex)
    for i in range(inst.n):
        op = np.array([[1.0 + 0j]])
        for j in range(inst.n):
            op = np.kron(op, X if j == i else np.eye(2))
        Hd += np.eye(N) - op
    Hd *= 0.5
    gaps = []
    for s in np.linspace(0, 1, steps):
        H = (1 - s) * Hd + s * Hp
        w = np.linalg.eigvalsh(H)
        gaps.append(float(w[1] - w[0]))
    k = int(np.argmin(gaps))
    return AdiabaticResult(inst.n, gaps[k], float(np.linspace(0, 1, steps)[k]),
                           "ok", time.perf_counter() - t0)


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
