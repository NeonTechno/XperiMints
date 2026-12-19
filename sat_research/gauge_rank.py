"""E19: Signed-incidence rank as a SAT/UNSAT separator for shared-dummy 2-CNF-to-3-CNF encodings.

Hypothesis (C1 refinement): For 3-CNF formulas encoding 2-variable constraints
(x_u = x_v or x_u != x_v) via the shared-dummy gadget — each constraint a <-> b
compiled to clauses (a∨b∨d), (a∨b∨¬d), (¬a∨¬b∨d), (¬a∨¬b∨¬d) with one shared
dummy variable d — the rank over R of the signed incidence matrix A determines
satisfiability:

  SAT   => rank_R(A) = n     (deficient by 1; n+1 columns including d)
  UNSAT => rank_R(A) = n + 1 (full column rank)

Mechanism: a satisfying assignment x* yields a null vector y with
y_v = (1 - 2*x*_v)/3 for original variables and y_d = 0. Each clause row then
has exactly one true original literal, making the weighted column sum zero.

The GF(2) rank does NOT separate (both SAT and UNSAT have rank n over GF(2));
the sign information that distinguishes them lives only over R.

This is a poly-time test (matrix rank via Gaussian elimination) but applies only
to the shared-dummy encoding family — not to random 3-SAT, per-gate-auxiliary
XOR chains, or pigeonhole. It is a restricted structural result, not a general
3-SAT algorithm.
"""
from __future__ import annotations

from dataclasses import dataclass

import numpy as np

from .instances import Instance
from .geometry import signed_incidence_matrix


@dataclass
class RankReport:
    name: str
    family: str
    n: int
    m: int
    status: str
    n_cols: int
    rank_real: int
    rank_gf2: int
    rank_deficient: bool
    separates: bool | None = None  # filled when compared against a paired instance


def gf2_rank(A: np.ndarray) -> int:
    """Rank of a matrix over GF(2) via Gaussian elimination."""
    M = (A.copy().astype(np.int64) % 2)
    m, n = M.shape
    rank = 0
    for col in range(n):
        pivot = None
        for row in range(rank, m):
            if M[row, col] == 1:
                pivot = row
                break
        if pivot is None:
            continue
        M[[rank, pivot]] = M[[pivot, rank]]
        for row in range(m):
            if row != rank and M[row, col] == 1:
                M[row] = (M[row] + M[rank]) % 2
        rank += 1
        if rank == m:
            break
    return rank


def rank_report(inst: Instance) -> RankReport:
    A = signed_incidence_matrix(inst)
    n_cols = A.shape[1]
    r_real = int(np.linalg.matrix_rank(A))
    r_gf2 = gf2_rank(A)
    return RankReport(
        name=inst.name,
        family=inst.family,
        n=inst.n,
        m=len(inst.clauses),
        status=inst.status,
        n_cols=n_cols,
        rank_real=r_real,
        rank_gf2=r_gf2,
        rank_deficient=r_real < n_cols,
    )


def null_vector_from_assignment(inst: Instance) -> np.ndarray | None:
    """Construct the candidate null vector y from a satisfying assignment.

    For shared-dummy encodings (tseitin_pair, equivalence_chain), the original
    variables are 1..(inst.n - 1) and the dummy is inst.n. The null vector is
    y_v = (1 - 2*x*_v)/3 for original variables, y_dummy = 0.

    Returns (y, max_residual) or None if UNSAT / model unavailable / residual too large.
    """
    if inst.status != "SAT" or inst.model is None:
        return None
    assign = {abs(l): (l > 0) for l in inst.model}
    total_vars = inst.n
    dummy = total_vars  # shared-dummy convention: highest var is the dummy
    y = np.zeros(total_vars)
    for v in range(1, total_vars + 1):
        if v == dummy:
            y[v - 1] = 0.0
        elif v in assign:
            y[v - 1] = (1.0 - 2.0 * float(assign[v])) / 3.0
        else:
            y[v - 1] = 0.0
    A = signed_incidence_matrix(inst)
    residual = A @ y
    max_residual = float(np.max(np.abs(residual))) if residual.size else 0.0
    if max_residual > 1e-9:
        return None
    return y


def full_functional_battery(inst: Instance) -> dict:
    """Compute a battery of poly-time functionals of the signed incidence matrix."""
    A = signed_incidence_matrix(inst)
    m, n = A.shape
    out = {
        "n_cols": n,
        "n_rows": m,
        "rank_real": int(np.linalg.matrix_rank(A)),
        "rank_gf2": gf2_rank(A),
        "rank_deficient": bool(np.linalg.matrix_rank(A) < n),
    }
    # Singular value spectrum
    sv = np.sort(np.linalg.svd(A, compute_uv=False))[::-1]
    out["sv_top1"] = float(sv[0]) if len(sv) > 0 else 0.0
    out["sv_top3_l2"] = float(np.linalg.norm(sv[:3])) if len(sv) >= 3 else float(np.linalg.norm(sv))
    out["sv_min"] = float(sv[-1]) if len(sv) > 0 else 0.0
    out["sv_num_zero"] = int(np.sum(sv < 1e-10))
    # Frobenius norm and determinant of A^T A (when square or tall)
    out["frobenius"] = float(np.linalg.norm(A, "fro"))
    if m >= n:
        G = A.T @ A
        out["det_ATA"] = float(np.linalg.det(G)) if n <= 20 else float("nan")
        out["logdet_ATA"] = float(np.linalg.slogdet(G)[1]) if n <= 20 else float("nan")
    else:
        out["det_ATA"] = float("nan")
        out["logdet_ATA"] = float("nan")
    # Trace of A^T A (= Frobenius^2) and trace of (A^T A)^2
    G = A.T @ A
    out["trace_ATA"] = float(np.trace(G))
    out["trace_ATA2"] = float(np.trace(G @ G))
    # Row sum vector (should be related to clause structure)
    row_sums = np.sum(A, axis=1)
    out["row_sum_std"] = float(np.std(row_sums))
    out["row_sum_abs_max"] = float(np.max(np.abs(row_sums))) if row_sums.size else 0.0
    # Column sum vector
    col_sums = np.sum(A, axis=0)
    out["col_sum_abs_max"] = float(np.max(np.abs(col_sums))) if col_sums.size else 0.0
    out["col_sum_nonzero"] = int(np.sum(np.abs(col_sums) > 1e-10))
    return out


def compare_pair(rep_sat: RankReport, rep_unsat: RankReport) -> dict:
    """Compare a SAT/UNSAT pair across all functionals."""
    A_sat = None  # caller passes instances for full comparison
    return {
        "sat_rank_real": rep_sat.rank_real,
        "unsat_rank_real": rep_unsat.rank_real,
        "sat_rank_gf2": rep_sat.rank_gf2,
        "unsat_rank_gf2": rep_unsat.rank_gf2,
        "sat_cols": rep_sat.n_cols,
        "unsat_cols": rep_unsat.n_cols,
        "rank_real_separates": rep_sat.rank_real != rep_unsat.rank_real,
        "rank_gf2_separates": rep_sat.rank_gf2 != rep_unsat.rank_gf2,
        "sat_deficient": rep_sat.rank_deficient,
        "unsat_deficient": rep_unsat.rank_deficient,
        "deficiency_pattern_matches": (
            rep_sat.rank_deficient and not rep_unsat.rank_deficient
        ),
    }
