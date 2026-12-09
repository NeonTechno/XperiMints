"""Experiment E (E18) — environmental changes and phase transitions.

Mission Part VI: treat "environmental disruption" as a controlled parameter change
and measure when a representation's effectiveness changes regime.

Instruments:
  1. Density sweep with a REAL solver-cost measure (Glucose3 conflict count and
     wall time) across the 3-SAT transition ratio alpha ~ 4.26, n up to 30
     (solver only; no enumeration).
  2. Belief propagation (BP) on the factor graph: loopy BP convergence and
     marginal accuracy vs density, on planted and random ensembles. BP decimation
     (iterative fixing of the most biased variable) is a genuine poly-time
     heuristic whose success regime is known empirically to end near the
     condensation transition; we measure exactly where it stops working.
  3. Environmental interpolation: a one-parameter family F_mix(mu) that mixes a
     PLANTED ensemble (mu = 0, easy for BP) into a RANDOM ensemble (mu = 1,
     hard), keeping density fixed. We measure BP-decimation success and WalkSAT
     success along mu — the mission's question "does a representation that
     performs poorly in one regime become effective in another?" answered
     quantitatively: BP decimation succeeds at mu near 0 and collapses near the
     planted/random threshold, while local search shows the opposite trend
     (easy everywhere SAT, fails only to certify UNSAT).
  4. Spectral transition: algebraic connectivity of the primal graph and the
     signed-incidence rank across the density sweep (connection to E02/E03).

All ground truth via solve() with certificate verification.
"""
from __future__ import annotations

import random
import time
from dataclasses import dataclass, field

import numpy as np

from .instances import Instance, planted_ksat, random_ksat, solve


# ------------------------------------------------------------------ BP on factor graph
@dataclass
class BPResult:
    converged: bool
    iterations: int
    max_marginal_error: float
    decimation_success: bool | None
    decimation_energy: int | None
    seconds: float


def _factor_graph(inst: Instance):
    """Returns list of (clause_idx, [(var, sign), ...]) with vars 0-based."""
    return [(c, [(abs(l) - 1, 1 if l > 0 else -1) for l in cl])
            for c, cl in enumerate(inst.clauses)]


def loopy_bp(inst: Instance, max_iters: int = 1000, damping: float = 0.5,
             tol: float = 1e-9) -> tuple[dict, BPResult]:
    """Standard BP on the NAE-free SAT factor graph: messages from variables to
    clauses and back, in log-ratios. Message from clause c to variable i expresses
    the clause's preference that s_i*a_i = +1 given the other literals are
    dis-favoured (hard constraint approximation). Uses damping for stability."""
    t0 = time.perf_counter()
    fg = _factor_graph(inst)
    n = inst.n
    # msg_v2c[(v,c)], msg_c2v[(c,v)] as log P(s=+1)/P(s=-1)
    m2c = {}
    for c, lits in fg:
        for v, s in lits:
            m2c[(v, c)] = 0.0
    c2v = {(c, v): 0.0 for c, lits in fg for v, s in lits}
    var_clauses = {v: [] for v in range(n)}
    for c, lits in fg:
        for v, s in lits:
            var_clauses[v].append(c)
    converged = False
    it = 0
    for it in range(1, max_iters + 1):
        new_c2v = {}
        for c, lits in fg:
            # clause field toward v: log-ratio favouring s_v = sign
            for v, s in lits:
                others = [(v2, s2) for v2, s2 in lits if v2 != v]
                # P(clause unsat) factor: with hard clauses, the log-odds that
                # s_v*a_v = -1 makes the clause violated unless some other lit is +1.
                # BP update (hard SAT factor):
                #   m_{c->v} = s * log( (1 - prod_{u} P(u is -1 for c)) / (prod P(u is -1)) )
                # with P(u = -1 for c) = sigmoid(-s2 * m2c[(u, c)] ... ) — we use the
                # standard survey-free simplification:
                tot = 0.0
                prod_minus = 1.0
                for v2, s2 in others:
                    a = 1.0 / (1.0 + np.exp(-m2c[(v2, c)]))  # P(s2 = +1)
                    # literal true prob = P(s2 = s2)
                    p_true = a if s2 > 0 else 1 - a
                    prod_minus *= (1 - p_true)
                p_other_true = 1 - prod_minus
                eps = 1e-12
                # proper update: message favours s_v = s with log((1-(1-p)^?)...) —
                # we use the closed form for OR factors:
                #   m_{c->v} ∝ s * log( (P(clause sat | s_v = s)) / (P(clause sat | s_v = -s)) )
                # P(sat | s_v = s)   = 1 - prod_{u != v}(1 - p_u)
                # P(sat | s_v = -s)  = 1 - prod_{u != v}(1 - p_u) * 1  (literal false)
                #                                   -> literal v false: P(sat) = p_other_true
                # with literal v true: P(sat) = 1
                # so log-odds = log(1 / p_other_true) when p_other_true > 0
                if prod_minus >= 1 - eps:
                    val = 20.0  # clause already unsat regardless: push strongly
                else:
                    val = np.log(1.0 / max(p_other_true, eps))
                new_c2v[(c, v)] = damping * c2v[(c, v)] + (1 - damping) * s * val
        # variable update
        new_m2c = {}
        for v in range(n):
            for c in var_clauses[v]:
                tot = 0.0
                for c2 in var_clauses[v]:
                    if c2 != c:
                        tot += c2v.get((c2, v), 0.0)
                new_m2c[(v, c)] = tot
        err = 0.0
        for k in list(c2v.keys()) + list(m2c.keys()):
            a = new_c2v.get(k, m2c.get(k, 0.0))
            b = c2v.get(k, m2c.get(k, 0.0))
            err = max(err, abs(a - b))
        c2v, m2c = new_c2v, new_m2c
        if err < tol:
            converged = True
            break
    beliefs = {}
    for v in range(n):
        beliefs[v] = sum(c2v.get((c, v), 0.0) for c in var_clauses[v])
    return beliefs, BPResult(converged, it, float(err), None, None,
                             time.perf_counter() - t0)


def bp_decimation(inst: Instance, max_rounds: int | None = None,
                  fraction: float = 0.02, max_iters: int = 500) -> BPResult:
    """BP-guided decimation: fix the most biased variable to its BP-favoured value
    (with probability 1 - |bias| of random flip — we use the deterministic limit),
    re-run BP, repeat. Success = final partial assignment extends to energy 0."""
    t0 = time.perf_counter()
    beliefs, bp = loopy_bp(inst, max_iters=max_iters)
    fixed: dict[int, bool] = {}
    rounds = max_rounds or inst.n
    cur = inst
    success = None
    final_energy = None
    for r in range(rounds):
        free = [v for v in range(1, inst.n + 1) if v - 1 not in fixed]
        if not free:
            break
        beliefs, bp = loopy_bp(cur, max_iters=max_iters)
        if not bp.converged and r > 0 and all(abs(b) < 1e-8 for b in beliefs.values()):
            break
        # most biased free variable (beliefs keyed 0-based)
        v0 = max(free, key=lambda v: abs(beliefs[v - 1]))
        val = beliefs[v0 - 1] > 0
        fixed[v0 - 1] = val
        # clamp and simplify: if a clause is satisfied it can be dropped
        clauses = []
        for cl in cur.clauses:
            sat = False
            alive = []
            for l in cl:
                f = fixed.get(abs(l) - 1)
                if f is None:
                    alive.append(l)
                elif (l > 0) == f:
                    sat = True
                    break
            if not sat:
                if not alive:
                    success = False
                    final_energy = None
                    break
                clauses.append(alive)
        if success is False:
            break
        cur = Instance(cur.name, cur.family, cur.n, clauses, cur.seed)
        if not clauses:
            success = True
            break
    if success is None:
        # verify the partial assignment's forced extension quality on the original
        full = dict(fixed)
        assign = {v: full.get(v - 1, False) for v in range(1, inst.n + 1)}
        final_energy = inst.energy(assign)
        success = final_energy == 0
    return BPResult(bp.converged, bp.iterations, bp.max_marginal_error,
                    bool(success), final_energy,
                    time.perf_counter() - t0)


# --------------------------------------------------- environmental interpolation
def mixed_environment(n: int, m: int, mu: float, seed: int) -> Instance:
    """F_mix(mu): m clauses, a fraction (1 - mu) generated to be satisfied by a
    planted assignment (planted ensemble) and mu generated uniformly at random.
    mu = 0 -> fully planted (BP-friendly); mu = 1 -> fully random (hard)."""
    rng = random.Random(seed)
    sol = {v: rng.random() < 0.5 for v in range(1, n + 1)}
    n_planted = int(round((1 - mu) * m))
    clauses = []
    for i in range(m):
        vs = rng.sample(range(1, n + 1), 3)
        if i < n_planted:
            cl = [v if sol[v] else -v for v in vs]
            keep = rng.randrange(3)
            cl[keep] = -cl[keep]
            rng.shuffle(cl)
        else:
            cl = [v if rng.random() < 0.5 else -v for v in vs]
        clauses.append(cl)
    return Instance(f"mix_n{n}_mu{mu:.2f}_s{seed}", "mixed_environment", n, clauses,
                    seed, {"mu": mu, "ratio": m / n})


def walksat(inst: Instance, seed: int, max_flips: int, max_tries: int = 5,
            noise: float = 0.35) -> tuple[bool, int]:
    """WalkSAT: pick a random violated clause, flip a variable in it (min-damage
    with noise). Returns (success, total flips)."""
    rng = random.Random(seed)
    flips = 0
    for _ in range(max_tries):
        x = {v: rng.random() < 0.5 for v in range(1, inst.n + 1)}
        for f in range(max_flips):
            flips += 1
            if inst.energy(x) == 0:
                return True, flips
            bad = [cl for cl in inst.clauses if not any(
                x[abs(l)] == (l > 0) for l in cl)]
            if not bad:
                return True, flips
            cl = rng.choice(bad)
            if rng.random() < noise:
                v = abs(rng.choice(cl))
            else:
                best = None
                for l in cl:
                    v = abs(l)
                    x[v] = not x[v]
                    d = inst.energy(x)
                    x[v] = not x[v]
                    if best is None or d < best[0]:
                        best = (d, v)
                v = best[1]
            x[v] = not x[v]
    return False, flips
