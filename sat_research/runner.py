"""Reproducible experiment framework: registry, CSV logging, figures."""
from __future__ import annotations

import csv
import math
import os
import random
import time
from dataclasses import asdict, is_dataclass

import numpy as np

RESULTS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
DATA = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "datasets")
FIG = os.path.join(RESULTS, "figures")


def ensure_dirs():
    os.makedirs(RESULTS, exist_ok=True)
    os.makedirs(DATA, exist_ok=True)
    os.makedirs(FIG, exist_ok=True)


def write_csv(name: str, rows: list[dict]):
    ensure_dirs()
    if not rows:
        return
    keys = sorted({k for r in rows for k in r.keys()})
    with open(os.path.join(DATA, name), "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=keys)
        w.writeheader()
        for r in rows:
            w.writerow({k: r.get(k, "") for k in keys})


def to_row(obj) -> dict:
    if is_dataclass(obj):
        return {k: v for k, v in asdict(obj).items()}
    if isinstance(obj, dict):
        return dict(obj)
    raise TypeError(obj)


def fit_scaling(sizes: list[int], times: list[float], candidates=("log", "exp")) -> dict:
    """Least-squares fits of log(time) ~ a + b*log(n) (power law) and
    log(time) ~ a + b*n (exponential). Returns R^2 for each; used cautiously,
    never as proof of asymptotics."""
    out = {}
    n = np.array(sizes, dtype=float)
    t = np.array(times, dtype=float)
    ok = (t > 0) & (n > 0)
    n, t = n[ok], t[ok]
    if len(n) < 3:
        return {"power_r2": None, "exp_r2": None, "power_b": None, "exp_b": None}
    ly = np.log(t)
    for name, lx, label in [("power", np.log(n), "power"), ("exp", n, "exp")]:
        A = np.vstack([np.ones_like(lx), lx]).T
        coef, res, *_ = np.linalg.lstsq(A, ly, rcond=None)
        pred = A @ coef
        ss_res = float(np.sum((ly - pred) ** 2))
        ss_tot = float(np.sum((ly - ly.mean()) ** 2))
        out[f"{label}_r2"] = 1 - ss_res / ss_tot if ss_tot > 0 else None
        out[f"{label}_b"] = float(coef[1])
    return out


def plot_lines(series: dict[str, tuple[list, list]], title: str, xlabel: str,
               ylabel: str, fname: str, logy: bool = True):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    ensure_dirs()
    fig, ax = plt.subplots(figsize=(6, 4))
    for label, (x, y) in series.items():
        ax.plot(x, y, marker="o", ms=3, lw=1.2, label=label)
    ax.set_xlabel(xlabel)
    ax.set_ylabel(ylabel)
    ax.set_title(title)
    if logy:
        ax.set_yscale("log")
    ax.legend(fontsize=8)
    ax.grid(alpha=0.3)
    fig.tight_layout()
    fig.savefig(os.path.join(FIG, fname), dpi=160)
    plt.close(fig)
