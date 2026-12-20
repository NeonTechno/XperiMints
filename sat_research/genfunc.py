"""Generating-function experiments: P_F(z) = sum_x z^{E_F(x)}.

Exact methods implemented:
  1. brute-force accumulation over all 2^n assignments (cost 2^n * m)
  2. inclusion-exclusion over consistent clause subsets:
        G(S) = 2^{n - |V(S)|} if S has no contradictory literal pair else 0
        N_j  = sum_S (-1)^{|S|-j} C(|S|, j) G(S)
     cost ~ 2^m * m
  3. treewidth DP along a min-fill elimination order (cost ~ 2^width * poly(m))

The constant coefficient of P_F equals #SAT (#P-complete in general). The DP cost
is exponential in treewidth, not in n: compression is real but width-bounded.
"""
from __future__ import annotations

import math
import time
from dataclasses import dataclass

import numpy as np

from .instances import Instance
from .geometry import primal_graph, min_fill_order
from .qubo import energy_vector


@dataclass
class GenFuncResult:
    method: str
    n: int
    m: int
    coeffs: list[int] | None
    nsat: int
    seconds: float
    peak_states: int = 0
    exact: bool = True


def brute_force_coeffs(inst: Instance) -> GenFuncResult:
    t0 = time.perf_counter()
    ev = energy_vector(inst)
    hist = np.bincount(ev, minlength=int(ev.max()) + 1)
    return GenFuncResult("brute", inst.n, len(inst.clauses),
                         [int(c) for c in hist], int(hist[0]),
                         time.perf_counter() - t0)


def _subset_G(inst: Instance):
    vars_of = [set(abs(l) for l in cl) for cl in inst.clauses]
    for mask in range(1 << len(inst.clauses)):
        vs = set()
        lits = {}
        consistent = True
        for i in range(len(inst.clauses)):
            if (mask >> i) & 1:
                vs |= vars_of[i]
                for l in inst.clauses[i]:
                    key = abs(l)
                    val = l > 0
                    if key in lits and lits[key] != val:
                        consistent = False
                        break
                    lits[key] = val
                if not consistent:
                    break
        if consistent:
            yield bin(mask).count("1"), 1 << (inst.n - len(vs))


def mobius_coeffs(inst: Instance, m_limit: int = 20) -> GenFuncResult | None:
    m = len(inst.clauses)
    if m > m_limit:
        return None
    t0 = time.perf_counter()
    Gs = [0] * (m + 1)
    for size, g in _subset_G(inst):
        Gs[size] += g
    coeffs = []
    for j in range(m + 1):
        s = 0
        for size in range(j, m + 1):
            s += ((-1) ** (size - j)) * math.comb(size, j) * Gs[size]
        coeffs.append(int(round(s)))
    return GenFuncResult("mobius", inst.n, m, coeffs, coeffs[0],
                         time.perf_counter() - t0)


def constant_term_via_inclusion_exclusion(inst: Instance, m_limit: int = 22) -> int | None:
    m = len(inst.clauses)
    if m > m_limit:
        return None
    t0 = time.perf_counter()
    total = 0
    for size, g in _subset_G(inst):
        total += (-1) ** size * g
    return int(total)


def treewidth_dp_coeffs(inst: Instance) -> GenFuncResult:
    """Exact DP for all coefficients of P_F(z) along a min-fill elimination order.

    State: (assignment of live processed variables, satisfaction bits of partially
    processed clauses) -> polynomial (dict violated-count -> number of completions).
    live = processed variables with at least one clause partner of higher position;
    every clause is complete exactly when its highest-position member is processed,
    and all its members are then live or just assigned. Cost ~ 2^{|live|+|open|}.
    """
    t0 = time.perf_counter()
    order, _ = min_fill_order(primal_graph(inst))
    pos = {v: i for i, v in enumerate(order)}
    m = len(inst.clauses)
    empty_violations = sum(1 for cl in inst.clauses if not cl)
    close_at = {i: [] for i in range(len(order) + 1)}
    open_at = {i: [] for i in range(len(order) + 1)}
    for ci, cl in enumerate(inst.clauses):
        if not cl:
            continue
        ps = [pos[abs(l)] for l in cl]
        open_at[min(ps)].append(ci)
        close_at[max(ps)].append(ci)

    def live_after(step):
        out = []
        for w in order[: step + 1]:
            if any(pos[u] > step for cl in inst.clauses if w in [abs(l) for l in cl]
                   for u in [abs(l) for l in cl] if u != w):
                out.append(w)
        return sorted(set(out))

    live_prev: list[int] = []
    state: dict[tuple, dict[int, int]] = {((), frozenset()): {0: 1}}
    peak = 1
    for step, v in enumerate(order):
        closing = close_at[step]
        opening = open_at[step]
        live_new = live_after(step)
        new_state: dict[tuple, dict[int, int]] = {}
        for (fassign, satbits), poly in state.items():
            fmap = dict(zip(live_prev, fassign))
            satmap = dict(satbits)
            for bit in (False, True):
                fmap2 = dict(fmap)
                fmap2[v] = bit
                sat2 = dict(satmap)
                for ci in opening:
                    sat2[ci] = any(fmap2[abs(l)] == (l > 0)
                                   for l in inst.clauses[ci] if pos[abs(l)] <= step)
                for ci in sat2:
                    if not sat2[ci] and v in [abs(l) for l in inst.clauses[ci]]:
                        if any(fmap2[abs(l)] == (l > 0) for l in inst.clauses[ci]
                               if pos[abs(l)] <= step):
                            sat2[ci] = True
                viol = 0
                for ci in closing:
                    if not sat2.get(ci, False):
                        viol += 1
                key_live = tuple(fmap2[u] for u in live_new)
                open_now = frozenset((ci, s) for ci, s in sat2.items()
                                     if any(pos[abs(l)] > step for l in inst.clauses[ci]))
                key = (key_live, open_now)
                target = new_state.setdefault(key, {})
                for deg, cnt in poly.items():
                    target[deg + viol] = target.get(deg + viol, 0) + cnt
        state = new_state
        live_prev = live_new
        peak = max(peak, len(state))
    final: dict[int, int] = {}
    for poly in state.values():
        for deg, cnt in poly.items():
            final[deg + empty_violations] = final.get(deg + empty_violations, 0) + cnt
    coeffs = [final.get(j, 0) for j in range(m + 1)]
    return GenFuncResult("treewidth_dp", inst.n, m, coeffs, coeffs[0],
                         time.perf_counter() - t0, peak_states=peak)
