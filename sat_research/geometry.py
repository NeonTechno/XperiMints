"""Constraint-graph geometry: primal/incidence graphs, spectra, width measures."""
from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field

import networkx as nx
import numpy as np

from .instances import Instance


@dataclass
class GeometryReport:
    name: str
    family: str
    n: int
    m: int
    status: str
    primal: dict = field(default_factory=dict)
    incidence: dict = field(default_factory=dict)
    widths: dict = field(default_factory=dict)
    misc: dict = field(default_factory=dict)


def primal_graph(inst: Instance) -> nx.Graph:
    g = nx.Graph()
    g.add_nodes_from(range(1, inst.n + 1))
    for cl in inst.clauses:
        vs = sorted(set(abs(l) for l in cl))
        for a, b in itertools.combinations(vs, 2):
            g.add_edge(a, b)
    return g


def incidence_graph(inst: Instance) -> nx.Graph:
    g = nx.Graph()
    for v in range(1, inst.n + 1):
        g.add_node(("v", v))
    for i, cl in enumerate(inst.clauses):
        g.add_node(("c", i))
        for l in cl:
            g.add_edge(("c", i), ("v", abs(l)))
    return g


def signed_incidence_matrix(inst: Instance) -> np.ndarray:
    """m x n matrix A, A[c][v] = +1 if v positively in clause c, -1 if negated, 0 else."""
    A = np.zeros((len(inst.clauses), inst.n))
    for i, cl in enumerate(inst.clauses):
        for l in cl:
            A[i, abs(l) - 1] = 1.0 if l > 0 else -1.0
    return A


def _spectra(g: nx.Graph, k: int = 8) -> dict:
    if g.number_of_nodes() == 0:
        return {}
    out = {}
    adj = nx.to_numpy_array(g, dtype=float)
    ev = np.linalg.eigvalsh(adj)
    out["adj_eigs_top"] = [float(x) for x in np.sort(ev)[::-1][:k]]
    out["spectral_radius"] = float(np.max(np.abs(ev)))
    L = nx.laplacian_matrix(g).toarray().astype(float)
    lev = np.linalg.eigvalsh(L)
    out["lap_eigs"] = [float(x) for x in np.sort(lev)[:k]]
    out["algebraic_connectivity"] = float(np.sort(lev)[1]) if len(lev) > 1 else 0.0
    out["lap_gap"] = (float(np.sort(lev)[1]) - float(np.sort(lev)[0])) if len(lev) > 1 else 0.0
    degs = [d for _, d in g.degree()]
    out["max_degree"] = int(max(degs))
    out["mean_degree"] = float(np.mean(degs))
    out["connected"] = bool(nx.is_connected(g))
    tri = sum(nx.triangles(g).values()) // 3 if g.number_of_nodes() else 0
    out["triangles"] = int(tri)
    out["girth_or_zero"] = int(nx.girth(g) if hasattr(nx, "girth") else 0) if tri == 0 else 0
    try:
        comms = nx.community.greedy_modularity_communities(g)
        out["n_communities"] = len(comms)
        out["modularity"] = float(nx.community.modularity(g, comms))
    except Exception:
        out["n_communities"] = -1
        out["modularity"] = float("nan")
    return out


def min_fill_order(g: nx.Graph) -> list:
    g = g.copy()
    order = []
    width = 0
    nodes = set(g.nodes())
    while nodes:
        best, best_fill = None, None
        for v in nodes:
            nbrs = [u for u in g.neighbors(v) if u in nodes]
            fill = 0
            for a, b in itertools.combinations(nbrs, 2):
                if not g.has_edge(a, b):
                    fill += 1
            if best_fill is None or fill < best_fill:
                best, best_fill = v, fill
        nbrs = [u for u in g.neighbors(best) if u in nodes]
        width = max(width, len(nbrs))
        for a, b in itertools.combinations(nbrs, 2):
            g.add_edge(a, b)
        order.append(best)
        nodes.discard(best)
    return order, width


def treewidth_upper_bound(inst: Instance) -> int:
    _, w = min_fill_order(primal_graph(inst))
    return w


def elimination_frontier_profile(inst: Instance, order: list) -> list[int]:
    """Frontier width along a variable elimination order: state-space width of a DP."""
    pos = {v: i for i, v in enumerate(order)}
    frontier = []
    live: set[int] = set()
    for i, v in enumerate(order):
        for cl in inst.clauses:
            vs = [abs(l) for l in cl]
            if v in vs and any(pos.get(u, -1) > i for u in vs):
                live.update(u for u in vs if pos.get(u, -1) > i)
        live.discard(v)
        frontier.append(len(live))
    return frontier


def automorphism_count(inst: Instance, max_n: int = 8) -> int:
    """Brute-force automorphism count of the signed clause structure, small n only."""
    if inst.n > max_n:
        return -1
    cls = [tuple(sorted((abs(l), l > 0) for l in cl)) for cl in inst.clauses]
    cnt = 0
    for perm in itertools.permutations(range(1, inst.n + 1)):
        p = {v: perm[v - 1] for v in range(1, inst.n + 1)}
        mapped = set()
        ok = True
        for cl in cls:
            mc = tuple(sorted((p[v], s) for v, s in cl))
            mapped.add(mc)
            if mc not in cls:
                ok = False
                break
        if ok and mapped == set(cls):
            cnt += 1
    return cnt


def geometry_report(inst: Instance) -> GeometryReport:
    pg, ig = primal_graph(inst), incidence_graph(inst)
    rep = GeometryReport(inst.name, inst.family, inst.n, len(inst.clauses), inst.status)
    rep.primal = _spectra(pg)
    rep.primal["num_vars"] = pg.number_of_nodes()
    rep.primal["num_edges"] = pg.number_of_edges()
    rep.incidence = _spectra(ig)
    A = signed_incidence_matrix(inst)
    sv = np.linalg.svd(A, compute_uv=False)
    rep.incidence["signed_rank"] = int(np.linalg.matrix_rank(A))
    rep.incidence["signed_sv_top"] = [float(x) for x in sv[:5]]
    order, tw = min_fill_order(pg)
    fp = elimination_frontier_profile(inst, order)
    rep.widths = {
        "treewidth_minfill_ub": tw,
        "frontier_width": int(max(fp)) if fp else 0,
        "bandwidth": int(_bandwidth(pg, order)),
    }
    rep.misc = {
        "automorphisms": automorphism_count(inst),
        "clause_var_ratio": len(inst.clauses) / inst.n,
    }
    return rep


def _bandwidth(g: nx.Graph, order: list) -> int:
    pos = {v: i for i, v in enumerate(order)}
    bw = 0
    for a, b in g.edges():
        bw = max(bw, abs(pos[a] - pos[b]))
    return bw


def spectral_distance(r1: GeometryReport, r2: GeometryReport) -> dict:
    d = {}
    for key in ("adj_eigs_top", "lap_eigs"):
        a = np.array(r1.primal.get(key, []))
        b = np.array(r2.primal.get(key, []))
        if len(a) and len(b):
            L = min(len(a), len(b))
            d[f"primal_{key}_l2"] = float(np.linalg.norm(np.sort(a)[::-1][:L] - np.sort(b)[::-1][:L]))
    for key in ("adj_eigs_top", "lap_eigs"):
        a = np.array(r1.incidence.get(key, []))
        b = np.array(r2.incidence.get(key, []))
        if len(a) and len(b):
            L = min(len(a), len(b))
            d[f"incidence_{key}_l2"] = float(np.linalg.norm(np.sort(a)[::-1][:L] - np.sort(b)[::-1][:L]))
    return d
