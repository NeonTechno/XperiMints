"""Experiment 27: functional transformations of f_F and E_F.

Definitions:
  f_F(x) = 1 if F(x) satisfied else 0
  E_F(x) = number of violated clauses
Transformations act on outputs; the domain (hypercube) is untouched, so the
computational content of the decision problem is unchanged. This module measures
what each transformation does and does not preserve.
"""
from __future__ import annotations

import math
import random
from dataclasses import dataclass

import numpy as np

import numpy as np

from .instances import Instance
from .qubo import energy_vector


@dataclass
class TransformResult:
    name: str
    preserves_argmin_E: bool | None      # None = not applicable
    preserves_argmax_f: bool | None
    min_value: float
    argmin_count: int
    note: str


def transform_outputs(ev: np.ndarray, kind: str, param: float = 1.0) -> np.ndarray:
    ev = ev.astype(float)
    if kind == "shift":
        return ev + param
    if kind == "scale_pos":
        return ev * param
    if kind == "scale_neg":
        return ev * (-param)
    if kind == "reflect":
        return (ev.max() - ev)
    if kind == "affine":
        return ev * param + 1.0
    if kind == "square":
        return ev ** 2
    if kind == "exp":
        return np.exp(param * ev)
    if kind == "log1p":
        return np.log1p(ev)
    if kind == "sigmoid":
        return 1.0 / (1.0 + np.exp(-param * (ev - ev.mean())))
    raise ValueError(kind)


def f_from_ev(ev: np.ndarray) -> np.ndarray:
    return (ev == 0).astype(float)


def run_transform_suite(inst: Instance) -> list[TransformResult]:
    ev = energy_vector(inst)
    f = f_from_ev(ev)
    gmin, gmax = float(ev.min()), float(ev.max())
    argmin = set(np.flatnonzero(ev == ev.min()).tolist())
    argmax_f = set(np.flatnonzero(f == 1).tolist())
    out = []
    for kind, param in [("shift", 3.0), ("scale_pos", 2.5), ("scale_neg", 2.5),
                        ("reflect", 0.0), ("affine", 2.0), ("square", 0.0),
                        ("exp", 1.0), ("log1p", 0.0), ("sigmoid", 2.0)]:
        t = transform_outputs(ev, kind, param)
        tmin = set(np.flatnonzero(t == t.min()).tolist())
        tmax = set(np.flatnonzero(t == t.max()).tolist())
        if kind in ("scale_neg", "reflect"):
            out.append(TransformResult(kind, None, argmax_f == tmax,
                                       float(t.min()), len(tmin),
                                       "min of t = max-relevant set of E"))
        else:
            out.append(TransformResult(kind, argmin == tmin, None,
                                       float(t.min()), len(tmin), ""))
    ft = transform_outputs(1.0 - f, "shift", 0.0)  # f itself as 0/1 energy
    out.append(TransformResult("f_as_indicator", argmin == set(np.flatnonzero(1 - f == (1 - f).min()).tolist()),
                               None, float(f.max()), int(f.sum()), "f=1 iff E=0"))
    return out


def monotone_argument() -> dict:
    """Exact mathematical statements verified by enumeration on random E vectors."""
    rng = random.Random(0)
    checks = {"shift": True, "scale_pos": True, "strict_monotone": True,
              "scale_neg_reverses": True, "nonlinear_preserves_argmin": True}
    for _ in range(2000):
        m = rng.randint(1, 8)
        ev = np.random.default_rng(rng.randrange(1 << 30)).integers(0, 5, size=m).astype(float)
        phi = rng.random() * 3
        a_min = set(np.flatnonzero(ev == ev.min()).tolist())
        for kind, t in [("shift", ev + phi), ("scale_pos", ev * (phi + 0.1)),
                        ("strict_monotone", np.log1p(ev * (phi + 0.1))),
                        ("nonlinear", ev ** 2 + phi)]:
            t_min = set(np.flatnonzero(t == t.min()).tolist())
            if a_min != t_min:
                checks[kind] = False
        t_neg = -ev * (phi + 0.1)
        if set(np.flatnonzero(t_neg == t_neg.max()).tolist()) != a_min:
            checks["scale_neg_reverses"] = False
    return checks
