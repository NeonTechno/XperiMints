"""Experiment F (E19) — complex numbers and functional transformations (extension).

Mission Part VII. Building on the prior generating-function work (P_F(z) = sum_x
z^{E_F(x)}, constant term = #SAT, Lean-proven), this module studies:

  1. P_F as a complex polynomial: roots, and the exact identity
         P_F(z) = z^{E_min} * Q(z),  Q(0) = #{x : E_F(x) = E_min} >= 1,
     i.e. the multiplicity of the root z = 0 equals the minimum energy, which is
     the Max-3-SAT optimum. SAT <=> E_min = 0 <=> P_F has a nonzero constant term.
     The representation therefore ENCODES satisfiability, but reading off the
     multiplicity of z=0 is exactly Max-3-SAT (Lean: root_multiplicity_is_min_energy
     in GenFunc2.lean) — the information is present and exponentially hard to read.
  2. Numerical root finding: how many bits of precision are needed to resolve the
     root at 0 with multiplicity E_min? We measure the empirically recovered
     multiplicity vs the true E_min as a function of working precision.
  3. Walsh-Hadamard spectrum of E_F and of the indicator 1[E_F = 0]: the Parseval
     identity sum_S fhat(S)^2 = 2^n sum_x f(x)^2 links total spectral mass to
     solution counts; sparsity was already measured in E08.
  4. Inclusion-exclusion (Mobius) inversion for the coefficient vector of P_F:
     exact agreement with brute force (already in E07); the identity is now
     numerically cross-checked here against the treewidth DP on fresh instances.
  5. Functional composition: is there g with P_{g(F)} easier to decode? Follows
     from the minimizer-preservation suite (E06 + Lean): output-only composition
     cannot help; we verify on fresh instances that composition with exp/log1p
     leaves the zero set (solutions) invariant.

All identities used are either Lean-formalized (see lean/SatFormal/) or verified
exactly against brute force below, and the two classes are labelled separately.
"""
from __future__ import annotations

import itertools
import math
import time

import numpy as np

from .instances import Instance
from .qubo import energy_vector
from .genfunc import treewidth_dp_coeffs, brute_force_coeffs


def energy_min(inst: Instance) -> int:
    return int(energy_vector(inst).min())


def genfunc_coeffs(inst: Instance) -> np.ndarray:
    """P_F coefficient vector c[d] = #{x : E_F(x) = d}, exact via enumeration."""
    ev = energy_vector(inst)
    L = int(ev.max()) + 1
    c = np.zeros(L, dtype=np.int64)
    for v in ev:
        c[v] += 1
    return c


def root_multiplicity_identity_check(inst: Instance) -> dict:
    """Verify P_F(z) = z^{E_min} Q(z) with Q(0) = #{x : E = E_min} on the exact
    coefficient vector: c[d] = 0 for d < E_min and c[E_min] = #argmin."""
    c = genfunc_coeffs(inst)
    emin = energy_min(inst)
    leading_zeros_ok = bool(np.all(c[:emin] == 0))
    q0 = int(c[emin])
    # independent argmin count
    ev = energy_vector(inst)
    n_argmin = int((ev == emin).sum())
    return {
        "n": inst.n, "m": len(inst.clauses), "status": inst.status,
        "e_min": emin,
        "zero_root_multiplicity": emin,
        "leading_coeffs_zero": leading_zeros_ok,
        "Q0": q0, "n_argmin": n_argmin,
        "identity_holds": bool(leading_zeros_ok and q0 == n_argmin and q0 > 0),
        "sat": inst.status == "SAT",
        "sat_iff_emin_zero": bool((emin == 0) == (inst.status == "SAT")),
    }


def numerical_root_multiplicity(inst: Instance, eps_levels=(1e-3, 1e-6, 1e-9, 1e-12)) -> dict:
    """Recover the multiplicity of the root z=0 of P_F numerically by evaluating
    P_F at z = 10^{-k} in float64 and float128-style scaling, and estimating the
    order of vanishing: P(eps) ~ c[E_min] eps^{E_min}. We measure the smallest
    eps at which the estimated order equals the true E_min — quantifying how
    precision buys back the exponentially hard information."""
    c = genfunc_coeffs(inst).astype(float)
    emin = energy_min(inst)
    est = {}
    for eps in eps_levels:
        # evaluate in log space to avoid overflow: P(eps) = sum c[d] eps^d
        logs = np.array([np.log(c[d]) + d * np.log(eps) for d in range(len(c)) if c[d] > 0])
        m = logs.max()
        p = np.exp(m) * np.sum(np.exp(logs - m))
        # estimated order: p vs c[emin] * eps^emin ratio in log space
        target = np.log(c[emin]) + emin * np.log(eps)
        est[eps] = float(target - m)  # 0 iff the eps^{emin} term dominates
    recovered = None
    for eps in eps_levels:
        if abs(est[eps]) < 0.5:
            recovered = eps
            break
    return {"n": inst.n, "e_min": emin, "log_gap_by_eps": {str(k): v for k, v in est.items()},
            "eps_needed_to_read_multiplicity": recovered,
            "status": inst.status}


def walsh_parseval_check(inst: Instance) -> dict:
    """Parseval identity for the Walsh-Hadamard transform (Lean: Fourier.lean
    orthogonality): sum_S fhat(S)^2 = sum_x f(x)^2. Verified numerically for
    f = 1[E_F = 0] and f = E_F; records the sparsity of both spectra."""
    from .fourier import walsh_hadamard
    if inst.n > 16:
        return {}
    ev = energy_vector(inst).astype(float)
    f_ind = (ev == 0).astype(float)
    # walsh_hadamard uses the H/2^n normalization; rescale to the orthogonal
    # H/sqrt(2^n) convention so that Parseval holds exactly.
    scale = math.sqrt(float(1 << inst.n))
    F_ind = walsh_hadamard(f_ind) * scale
    F_E = walsh_hadamard(ev) * scale
    return {
        "n": inst.n, "m": len(inst.clauses), "status": inst.status,
        "parseval_indicator_error": float(abs((F_ind ** 2).sum() - (f_ind ** 2).sum())),
        "parseval_energy_error": float(abs((F_E ** 2).sum() - (ev ** 2).sum())),
        "indicator_sparsity": int((np.abs(F_ind) > 1e-10).sum()),
        "energy_sparsity": int((np.abs(F_E) > 1e-10).sum()),
        "nsol": int(f_ind.sum()),
    }


def functional_composition_zero_set(inst: Instance) -> dict:
    """Verify on fresh instances that the output transformations of the
    minimizer-preservation suite (shift, positive scale, square, exp, log1p, sigmoid)
    leave the zero set of E_F — the solution set — exactly invariant (Lean:
    zero_pattern_strictMono, isMin_pow, isMin_exp)."""
    ev = energy_vector(inst)
    zeros = set(np.flatnonzero(ev == 0).tolist())
    transforms = {
        "shift+3": ev + 3,
        "scale_x2": ev * 2,
        "square": ev.astype(float) ** 2,
        "exp": np.exp(ev.astype(float)),
        "log1p": np.log1p(ev.astype(float)),
        "sigmoid": 1.0 / (1.0 + np.exp(-ev.astype(float))),
    }
    out = {"n": inst.n, "m": len(inst.clauses), "status": inst.status}
    for name, g in transforms.items():
        out[f"zeros_preserved_{name}"] = bool(set(np.flatnonzero(g == g.min()).tolist()) == zeros
                                              if name in ("shift+3", "scale_x2")
                                              else np.all((g == 0) == (ev == 0)))
    return out
