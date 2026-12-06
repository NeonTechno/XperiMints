"""Effective computational dimension: candidate measures and compression tests.

Measures implemented (all exactly computed for small instances):
  - treewidth upper bound (min-fill)
  - frontier/elimination width
  - bandwidth
  - BDD width proxy: number of distinct DP states per layer along a min-fill order
  - Fourier sparsity of f_F (n <= 20)
  - primal graph edge count, signed incidence rank

A transformation T "compresses" instance F iff |T(F)| is polynomially bounded in
|F| while preserving satisfiability exactly. The experiments measure which
measures stay small on which families, and demonstrate exponential blowup on
expander-like families (no compression for arbitrary 3-SAT).
"""
from __future__ import annotations

from dataclasses import dataclass, field

import numpy as np

from .instances import Instance
from .geometry import primal_graph, min_fill_order, elimination_frontier_profile
from .fourier import fourier_report


@dataclass
class DimensionReport:
    name: str
    family: str
    n: int
    m: int
    status: str
    treewidth_ub: int
    frontier_width: int
    bandwidth: int
    bdd_width: int
    fourier_sparsity: int | None
    primal_edges: int
    signed_rank: int


def bdd_width(inst: Instance, order: list) -> int:
    """DP-state width: number of distinct (assignment of live processed variables,
    set of open clauses not yet satisfied) states per layer of the exact
    satisfiability DP along `order`. Exponentially bounded by frontier width;
    standard lower-bound proxy for BDD width of f_F."""
    pos = {v: i for i, v in enumerate(order)}
    close_at = {}
    open_at = {}
    for ci, cl in enumerate(inst.clauses):
        ps = [pos[abs(l)] for l in cl]
        open_at.setdefault(min(ps), []).append(ci)
        close_at.setdefault(max(ps), []).append(ci)

    def live_after(step):
        out = set()
        for w in order[: step + 1]:
            for cl in inst.clauses:
                ls = [abs(l) for l in cl]
                if w in ls and any(pos[u] > step for u in ls if u != w):
                    out.add(w)
        return sorted(out)

    live_prev: list[int] = []
    states = {((), frozenset())}
    widths = []
    for step, v in enumerate(order):
        closing = close_at.get(step, [])
        opening = open_at.get(step, [])
        live_new = live_after(step)
        new_states = set()
        for fassign, pending in states:
            fmap = dict(zip(live_prev, fassign))
            for bit in (False, True):
                fmap[v] = bit
                nf = tuple(fmap[u] for u in live_new)
                new_pending = set(pending)
                for ci in opening:
                    if not any(fmap[abs(l)] == (l > 0)
                               for l in inst.clauses[ci] if pos[abs(l)] <= step):
                        new_pending.add(ci)
                for ci in list(new_pending):
                    if v in [abs(l) for l in inst.clauses[ci]] and any(
                            fmap[abs(l)] == (l > 0)
                            for l in inst.clauses[ci] if pos[abs(l)] <= step):
                        new_pending.discard(ci)
                new_pending -= set(closing)
                new_states.add((nf, frozenset(new_pending)))
        states = new_states
        live_prev = live_new
        widths.append(len(states))
    return max(widths) if widths else 0


def dimension_report(inst: Instance) -> DimensionReport:
    pg = primal_graph(inst)
    order, tw = min_fill_order(pg)
    fp = elimination_frontier_profile(inst, order)
    fr = fourier_report(inst)
    from .geometry import signed_incidence_matrix, _bandwidth
    A = signed_incidence_matrix(inst)
    return DimensionReport(
        inst.name, inst.family, inst.n, len(inst.clauses), inst.status,
        tw, int(max(fp)) if fp else 0, _bandwidth(pg, order),
        bdd_width(inst, order), fr.f_sparsity if fr else None,
        pg.number_of_edges(), int(np.linalg.matrix_rank(A)),
    )
