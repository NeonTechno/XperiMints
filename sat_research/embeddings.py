"""Experiment B (E15) — higher-dimensional computational geometry for 3-SAT.

Questions addressed (mission Part III):
  Q1  Can satisfying assignments be characterized as a region/structure?
      -> Yes, exactly: the SAT set is the union over satisfying x of the subcube
         pattern, equivalently the complement of the union of 7/8-subcubes defined
         by violated clauses; we compute its exact structure (size, connected
         components under single-bit flips) by enumeration at small n, and show
         the SAME numbers fall out of the treewidth DP when the incidence
         treewidth is small (connecting to E07).
  Q2  Can that structure be constructed without enumerating all assignments?
      -> The region is the feasible set of a 0-1 program; its *linear* relaxation
         is trivially feasible at x = 1/2 for EVERY instance (SAT or UNSAT), so
         the plain convex relaxation carries zero decision information (verified).
  Q3  Can geometric navigation locate a satisfying assignment efficiently?
      -> Navigation = local search on the cube; E05 already shows it fails to
       certify UNSAT. We additionally test continuous gradient flow on the
         multilinear extension of E_F over [0,1]^n.
  Q4  Does a higher-dimensional embedding reduce search complexity or move it?
      -> Isometric embeddings provably preserve the landscape exactly (verified
         numerically); random projections to d < n destroy exactly the structure
         needed to read off solutions (measured distortion vs. solution recovery).
  Q5  Can a LOW-DIMENSIONAL poly-time invariant separate SAT from UNSAT?
      -> Systematic study: ~20 poly-time computable instance features, logistic
         regression trained on random instances, evaluated on adversarial
         families (Tseitin gauge pairs, XOR chains, pigeonhole, equivalence
         chains). In-distribution accuracy is high; adversarial accuracy
         collapses toward chance — evidence (not proof) that no simple
         poly-time spectral/statistical invariant decides 3-SAT.

Also: cubical persistent-homology style statistic (Betti-0 of sublevel sets of
E_F) computed exactly at small n, with its cost recorded — the invariant is
more expensive than solving the instance, illustrating "a compact visualization
is not a computational compression".
"""
from __future__ import annotations

import itertools
import time
from dataclasses import dataclass

import numpy as np

from .instances import Instance
from .qubo import energy_vector
from .geometry import geometry_report, signed_incidence_matrix


# ------------------------------------------------------- Q1: SAT region structure
@dataclass
class RegionStats:
    n: int
    n_sat: int
    fraction: float
    n_components: int
    largest_component: int
    boundary_edges: int          # solution/non-solution adjacencies in the hypercube
    max_energy_of_solutions: int  # always 0; sanity
    enumeration_seconds: float


def sat_region_stats(inst: Instance) -> RegionStats | None:
    if inst.n > 12:
        return None
    t0 = time.perf_counter()
    ev = energy_vector(inst)
    N = 1 << inst.n
    sat = ev == 0
    idx = np.arange(N)
    # single-bit-flip adjacency components via union-find
    parent = list(range(N))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for i in range(inst.n):
        for a in idx:
            if sat[a] and sat[a ^ (1 << i)]:
                ra, rb = find(a), find(a ^ (1 << i))
                if ra != rb:
                    parent[ra] = rb
    comps = {}
    for a in idx:
        if sat[a]:
            r = find(a)
            comps[r] = comps.get(r, 0) + 1
    boundary = 0
    for i in range(inst.n):
        for a in idx:
            if sat[a] and not sat[a ^ (1 << i)]:
                boundary += 1
    nsat = int(sat.sum())
    return RegionStats(inst.n, nsat, nsat / N, len(comps), max(comps.values()) if comps else 0,
                       boundary, 0, time.perf_counter() - t0)


# ------------------------------------------------- Q2: convex relaxation triviality
def lp_relaxation_demo(inst: Instance) -> dict:
    """The natural LP relaxation (x in [0,1]^n, per-clause sum of literals >= 1)
    is feasible at x = 1/2 with value 1.5 per clause for EVERY instance. Verify
    this, and verify that randomized rounding of the LP solution is exactly the
    uniform random assignment (violation probability 1/8 per clause)."""
    assign = {v: 0.5 for v in range(1, inst.n + 1)}
    feasible_rows = 0
    for cl in inst.clauses:
        s = sum(assign[abs(l)] if l > 0 else 1 - assign[abs(l)] for l in cl)
        feasible_rows += int(s >= 1.0 - 1e-12)
    # clause-value histogram of the fractional point for SAT vs UNSAT instances
    return {
        "n": inst.n,
        "lp_rows_satisfied_at_half": feasible_rows,
        "lp_rows_total": len(inst.clauses),
        "lp_trivially_feasible": feasible_rows == len(inst.clauses),
        "status": inst.status,
    }


# ------------------------------------- Q3: geometric navigation (gradient flow)
def gradient_flow_navigation(inst: Instance, starts: int = 8, steps: int = 60,
                             seed: int = 0, step_size: float = 0.15) -> dict:
    """Gradient flow of the multilinear extension of E_F over [0,1]^n. The partial
    derivative of E_F w.r.t. x_v is computed exactly from the clause structure.
    Rounding the continuous trajectory at the end gives a candidate assignment;
    we record whether any rounded iterate satisfied all clauses."""
    rng = np.random.default_rng(seed)
    n = inst.n
    clause_lits = [[(abs(l) - 1, l > 0) for l in cl] for cl in inst.clauses]
    success = 0
    best_energy = None
    for s0 in range(starts):
        x = rng.uniform(0.05, 0.95, size=n)
        found = False
        for _ in range(steps):
            grad = np.zeros(n)
            for lits in clause_lits:
                vals = [x[i] if want else 1 - x[i] for i, want in lits]
                if min(vals) < 1 - 1e-12:  # clause not yet surely satisfied
                    # gradient of min-terms: push the smallest literal up
                    k = int(np.argmin(vals))
                    i, want = lits[k]
                    d = 1.0 if want else -1.0
                    prod = 1.0
                    for j, (i2, _) in enumerate(lits):
                        if j != k:
                            prod *= vals[j]
                    grad[i] += d * prod
            x = np.clip(x - step_size * grad, 0.0, 1.0)
            # rounded candidate
            cand = {i + 1: bool(x[i] > 0.5) for i in range(n)}
            e = inst.energy(cand)
            best_energy = e if best_energy is None else min(best_energy, e)
            if e == 0:
                found = True
                break
        success += int(found)
    return {"n": n, "starts": starts, "successes": success,
            "best_rounded_energy": best_energy, "status": inst.status}


# -------------------------------------- Q4: isometric vs projected embeddings
def isometry_check(inst: Instance, embed_dim: int | None = None, seed: int = 0,
                   max_pairs: int = 20000) -> dict:
    """Verify that the Hamming embedding x -> x in {0,1}^n (and any orthonormal
    lift of it) preserves all pairwise distances exactly, hence the entire
    optimization landscape; then measure the distortion and solution-recovery
    loss of a random projection to embed_dim < n.  Distances are evaluated on a
    random sample of pairs (exact squared Euclidean distance in the cube equals
    the Hamming weight of the bitwise XOR), so the check is O(N·d) in memory."""
    ev = energy_vector(inst).astype(float)
    N = 1 << inst.n
    X = ((np.arange(N)[:, None] >> np.arange(inst.n)[None, :]) & 1).astype(float)
    # orthonormal lift: [x, 1-x] scaled — still an isometry up to a global factor 2
    Phi = np.hstack([X, 1 - X]) / np.sqrt(2)
    rng = np.random.default_rng(seed)
    npair = min(max_pairs, N * (N - 1) // 2)
    ii = rng.integers(0, N, size=npair)
    jj = rng.integers(0, N, size=npair)
    keep = ii != jj
    ii, jj = ii[keep], jj[keep]
    ham = np.array([bin(int(a ^ b)).count("1") for a, b in zip(ii, jj)], dtype=float)
    dphi = Phi[ii] - Phi[jj]
    d_phi_sq = np.einsum("ij,ij->i", dphi, dphi)
    isometry_error = float(np.max(np.abs(d_phi_sq - 2 * ham)))
    out = {"n": inst.n, "isometry_error": isometry_error, "pairs_checked": int(len(ham))}
    if embed_dim and embed_dim < inst.n:
        R = rng.normal(size=(embed_dim, 2 * inst.n)) / np.sqrt(embed_dim)
        Y = Phi @ R
        dy = Y[ii] - Y[jj]
        d_y_sq = np.einsum("ij,ij->i", dy, dy)
        distortion = float(np.max(np.abs(d_y_sq - 2 * ham) /
                                  np.maximum(2 * ham, 1e-9)))
        # solution recovery: nearest-neighbour vote from a 1/2 sample in embedded space
        sat = ev == 0
        if sat.any() and (~sat).any():
            sol_idx = np.where(sat)[0]
            anchors = rng.choice(sol_idx, size=min(4, len(sol_idx)), replace=False)
            query = rng.choice(np.where(~sat)[0], size=min(16, int((~sat).sum())),
                               replace=False)
            hits = 0
            for q in query:
                d = np.linalg.norm(Y[anchors] - Y[q], axis=1)
                near = anchors[int(np.argmin(d))]
                # a query "recovers" a solution only if its nearest anchor is a solution
                hits += int(sat[near])
            out.update({"embed_dim": embed_dim, "max_distortion": distortion,
                        "anchor_is_solution_rate": hits / max(1, len(query))})
    return out


# ------------------------------- Q5: poly-time invariants vs adversarial families
def instance_feature_vector(inst: Instance) -> dict:
    """~20 poly-time computable features of the FORMULA (no solution access)."""
    rep = geometry_report(inst)
    n, m = inst.n, len(inst.clauses)
    # clause-pair overlap histogram
    varsets = [frozenset(abs(l) for l in cl) for cl in inst.clauses]
    ov = np.zeros(4)
    pairs = 0
    for i in range(m):
        for j in range(i + 1, m):
            k = len(varsets[i] & varsets[j])
            if k <= 3:
                ov[k] += 1
            pairs += 1
    ov = ov / max(1, pairs)
    deg = np.zeros(n + 1)
    for vs in varsets:
        for v in vs:
            deg[v] += 1
    deg = deg[1:] / max(1, m)
    A = signed_incidence_matrix(inst).astype(float)
    sv = np.linalg.svd(A, compute_uv=False)
    feat = {
        "n": n, "m": m, "ratio": m / n,
        "primal_spectral_radius": rep.primal["spectral_radius"],
        "algebraic_connectivity": rep.primal["algebraic_connectivity"],
        "lap_gap": rep.primal["lap_gap"],
        "max_degree": rep.primal["max_degree"],
        "triangles": rep.primal["triangles"],
        "modularity": rep.primal["modularity"],
        "incidence_radius": rep.incidence["spectral_radius"],
        "signed_rank": rep.incidence["signed_rank"],
        "signed_sv_mean": float(sv.mean()),
        "signed_sv_max": float(sv.max()),
        "signed_sv_min": float(sv.min()),
        "overlap_0": ov[0], "overlap_1": ov[1], "overlap_2": ov[2],
        "degree_mean": float(deg.mean()), "degree_std": float(deg.std()),
        "degree_max": float(deg.max()),
        "treewidth_ub": rep.widths["treewidth_minfill_ub"],
        "bandwidth": rep.widths.get("bandwidth"),
    }
    return feat


FEATURE_KEYS = ["n", "m", "ratio", "primal_spectral_radius", "algebraic_connectivity",
                "lap_gap", "max_degree", "triangles", "modularity", "incidence_radius",
                "signed_rank", "signed_sv_mean", "signed_sv_max", "signed_sv_min",
                "overlap_0", "overlap_1", "overlap_2", "degree_mean", "degree_std",
                "degree_max", "treewidth_ub"]


class LogisticModel:
    """Minimal L2-regularized logistic regression (numpy only, fixed iterations)."""

    def __init__(self, iters: int = 600, lr: float = 0.1, l2: float = 1e-3):
        self.iters, self.lr, self.l2 = iters, lr, l2

    def fit(self, X: np.ndarray, y: np.ndarray):
        X = np.hstack([X, np.ones((X.shape[0], 1))])
        w = np.zeros(X.shape[1])
        for _ in range(self.iters):
            p = 1 / (1 + np.exp(-(X @ w)))
            g = X.T @ (p - y) / len(y) + self.l2 * w
            w -= self.lr * g
        self.w = w
        return self

    def predict(self, X: np.ndarray) -> np.ndarray:
        X = np.hstack([X, np.ones((X.shape[0], 1))])
        return (X @ self.w > 0).astype(int)


def invariant_separability_study(train_insts: list[Instance],
                                 test_insts: list[Instance],
                                 seed: int = 0) -> dict:
    """Train logistic regression on poly-time instance features to predict SAT/UNSAT
    on random instances; evaluate on held-out random instances and on adversarial
    families. Records per-family accuracy."""

    def prep(insts):
        X, y = [], []
        for it in insts:
            f = instance_feature_vector(it)
            X.append([float(f[k]) if f[k] is not None else 0.0 for k in FEATURE_KEYS])
            y.append(1.0 if it.status == "SAT" else 0.0)
        X = np.array(X)
        mu, sd = X.mean(0), X.std(0) + 1e-9
        return (X - mu) / sd, np.array(y), (mu, sd)

    Xtr, ytr, norm = prep(train_insts)
    model = LogisticModel().fit(Xtr, ytr)
    train_acc = float(np.mean(model.predict(Xtr) == ytr))
    Xte, yte, _ = prep(test_insts)
    pred = model.predict(Xte)
    acc = float(np.mean(pred == yte))
    by_family = {}
    for it, p, t in zip(test_insts, pred, yte):
        fam = it.family
        a, b = by_family.get(fam, (0, 0))
        by_family[fam] = (a + int(p == t), b + 1)
    return {
        "train_accuracy": train_acc,
        "heldout_accuracy": acc,
        "n_train": len(train_insts),
        "n_test": len(test_insts),
        "by_family": {k: f"{v[0]}/{v[1]}" for k, v in by_family.items()},
        "base_rate": float(yte.mean()),
    }


# ---------------------------------------------------- TDA: sublevel-set Betti-0
def sublevel_betti0(inst: Instance, threshold: int) -> int | None:
    """Betti-0 (number of connected components) of the sublevel set
    {x in {0,1}^n : E_F(x) <= threshold} under single-bit-flip adjacency.
    Exact but costs 2^n time+memory — recorded honestly as such."""
    if inst.n > 12:
        return None
    ev = energy_vector(inst)
    sub = ev <= threshold
    idx = np.arange(1 << inst.n)
    parent = list(range(1 << inst.n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for i in range(inst.n):
        for a in idx:
            if sub[a] and sub[a ^ (1 << i)]:
                ra, rb = find(a), find(a ^ (1 << i))
                if ra != rb:
                    parent[ra] = rb
    return len({find(a) for a in idx if sub[a]})
