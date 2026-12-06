"""Walsh-Hadamard (Boolean Fourier) analysis of f_F and E_F on the hypercube."""
from __future__ import annotations

import math
import time
from dataclasses import dataclass

import numpy as np

from .instances import Instance
from .qubo import energy_vector


@dataclass
class FourierReport:
    name: str
    family: str
    n: int
    m: int
    status: str
    f_sparsity: int
    f_support_frac: float
    E_sparsity: int
    E_max_coeff: float
    f_fourier_entropy: float
    seconds: float


def walsh_hadamard(x: np.ndarray) -> np.ndarray:
    n = int(math.log2(len(x)))
    h = x.astype(np.float64).copy()
    step = 1
    while step < len(h):
        for i in range(0, len(h), step * 2):
            a = h[i:i + step].copy()
            b = h[i + step:i + 2 * step].copy()
            h[i:i + step] = a + b
            h[i + step:i + 2 * step] = a - b
        step *= 2
    return h / len(x)


def fourier_report(inst: Instance, tol: float = 1e-10) -> FourierReport | None:
    if inst.n > 20:
        return None
    t0 = time.perf_counter()
    ev = energy_vector(inst)
    f = (ev == 0).astype(np.float64)
    Ff = walsh_hadamard(f)
    FE = walsh_hadamard(ev.astype(np.float64))
    sparsity_f = int(np.sum(np.abs(Ff) > tol))
    sparsity_E = int(np.sum(np.abs(FE) > tol))
    p = np.abs(Ff) ** 2
    s = p.sum()
    p = p / s if s > 0 else p
    p = p[p > tol]
    ent = float(-(p * np.log2(p)).sum()) if len(p) else 0.0
    return FourierReport(inst.name, inst.family, inst.n, len(inst.clauses), inst.status,
                         sparsity_f, float(f.mean()), sparsity_E, float(np.max(np.abs(FE))),
                         ent, time.perf_counter() - t0)
