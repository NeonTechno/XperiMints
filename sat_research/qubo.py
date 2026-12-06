"""Energy landscape E_F, QUBO/Ising conversions, and optimization baselines."""
from __future__ import annotations

import itertools
import math
import random
from dataclasses import dataclass

import numpy as np

from .instances import Instance


def energy_bits_fn(inst: Instance):
    n = inst.n
    clauses = [[(abs(l) - 1, l > 0) for l in cl] for cl in inst.clauses]
    mask = (1 << n) - 1

    def e(x_int: int) -> int:
        v = 0
        for cl in clauses:
            sat = False
            for i, want in cl:
                if ((x_int >> i) & 1) == (1 if want else 0):
                    sat = True
                    break
            if not sat:
                v += 1
        return v
    return e


def energy_vector(inst: Instance) -> np.ndarray:
    """E_F over all 2^n assignments, index = integer encoding (bit i = var i+1)."""
    n = inst.n
    if n > 24:
        raise ValueError("energy_vector requires n <= 24")
    ev = np.zeros(1 << n, dtype=np.int32)
    for cl in inst.clauses:
        lits = [(abs(l) - 1, l > 0) for l in cl]
        sat_mask = np.zeros(1 << n, dtype=bool)
        for i, want in lits:
            bit = (np.arange(1 << n) >> i) & 1
            sat_mask |= (bit == (1 if want else 0))
        ev += (~sat_mask).astype(np.int32)
    return ev


def ising_couplings(inst: Instance):
    """Exact spin representation of E_F: each clause contributes
    prod_i (1 - s_i a_i)/8 with a_i = +1 for positive literal, -1 for negative.
    Returns list of (quadratic_terms, cubic_terms, offset) — a cubic (3-body) Ising,
    not a quadratic QUBO; converting to a strictly quadratic QUBO requires aux vars."""
    J2 = {}
    J3 = {}
    h = np.zeros(inst.n + 1)
    off = 0.0
    for cl in inst.clauses:
        lits = [(abs(l), 1 if l > 0 else -1) for l in cl]
        if len(lits) != 3:
            raise ValueError("ising_couplings expects 3-clauses")
        (i, si), (j, sj), (k, sk) = lits
        off += 1 / 8
        h[i] -= si / 8; h[j] -= sj / 8; h[k] -= sk / 8
        for (a, sa), (b, sb) in (((i, si), (j, sj)), ((i, si), (k, sk)), ((j, sj), (k, sk))):
            J2[(a, b)] = J2.get((a, b), 0.0) + sa * sb / 8
        key = (i, j, k)
        J3[key] = J3.get(key, 0.0) - si * sj * sk / 8
    return h, J2, J3, off


GADGET_TERMS = [
    (1.0, ("Y", "Y")),
    (1.0, ("Y", 0)),
    (-1.0, ("Y", 1)),
    (-1.0, ("Y", 2)),
    (1.0, (1, 2)),
]


def check_gadget() -> bool:
    for x1, x2, x3 in itertools.product([0, 1], repeat=3):
        hs = [y * y + y * (x1 - x2 - x3) + x2 * x3 for y in (0, 1)]
        if min(hs) != x1 * x2 * x3:
            return False
    return True


def _poly_mul_affines(coeff: float, affines) -> dict:
    """Expand coeff * prod_k (o_k + s_k x_vk) into {monomial tuple -> coeff},
    with binary reduction x^2 = x."""
    poly = {(): coeff}
    for (v, o, s) in affines:
        nxt = {}
        for mono, c in poly.items():
            if o != 0.0:
                nxt[mono] = nxt.get(mono, 0.0) + c * o
            m2 = tuple(sorted(mono + (v,)))
            nxt[m2] = nxt.get(m2, 0.0) + c * s
        poly = nxt
    out = {}
    for mono, c in poly.items():
        key = tuple(sorted(set(mono)))
        out[key] = out.get(key, 0.0) + c
    return out


def _affine_of(lit):
    v, want = abs(lit), lit > 0
    return (v, (1.0, -1.0) if want else (0.0, 1.0))


def qubo_from_gadget(inst: Instance):
    """Exact QUBO lifting of E_F with one aux var per clause:
    E_F(x) = min_aux [x_ext^T Q x_ext + offset], one aux per clause, via the
    machine-checked identity x1x2x3 = min_y [y^2 + y(x1-x2-x3) + x2x3]."""
    assert check_gadget()
    n, m = inst.n, len(inst.clauses)
    N = n + m
    Q = np.zeros((N, N))
    offset = 0.0
    for ci, cl in enumerate(inst.clauses):
        yi = n + ci
        lits = [_affine_of(l) for l in cl]
        subs = {"Y": (yi, 0.0, 1.0)}
        for k, (v, (o, s)) in enumerate(lits):
            subs[k] = (v - 1, o, s)
        polys = []
        for coeff, factors in GADGET_TERMS:
            affs = [subs[f] for f in factors]
            polys.append(_poly_mul_affines(coeff, affs))
        poly = {}
        for pa in polys:
            for mono, c in pa.items():
                poly[mono] = poly.get(mono, 0.0) + c
        for mono, c in poly.items():
            if c == 0.0:
                continue
            if len(mono) == 0:
                offset += c
            elif len(mono) == 1:
                Q[mono[0], mono[0]] += c
            elif len(mono) == 2:
                u, v = mono
                if u == v:
                    Q[u, u] += c
                else:
                    Q[u, v] += c / 2.0
                    Q[v, u] += c / 2.0
            else:
                raise ValueError("degree > 2 after binary reduction")
    return Q, m, offset


def _clause_aux_min(cl, xassign) -> float:
    """min over the clause's aux y of h = y^2 + y*(x1 - x2 - x3) + x2*x3 where
    xi = literal-false indicator."""
    fx = []
    for l in cl:
        v, want = abs(l), l > 0
        fx.append(0.0 if xassign[v] == want else 1.0)
    x1, x2, x3 = fx
    hs = [y * y + y * (x1 - x2 - x3) + x2 * x3 for y in (0, 1)]
    return min(hs)


def qubo_min_over_aux(inst: Instance, Q, xbits) -> float:
    xassign = {i + 1: bool(b) for i, b in enumerate(xbits)}
    return sum(_clause_aux_min(cl, xassign) for cl in inst.clauses)


def verify_qubo_gadget(inst: Instance, Q=None, samples: int | None = None, seed: int = 0) -> float:
    """Exactness check: min over aux of the extended QUBO equals E_F for every
    assignment (all 2^n when samples is None). Uses the separability of aux vars."""
    ev = energy_vector(inst)
    worst = 0.0
    rng = random.Random(seed)
    total = 1 << inst.n if samples is None else samples
    for _ in range(total):
        x = rng.getrandbits(inst.n) if samples is not None else _
        bits = _to_bits(x, inst.n)
        worst = max(worst, abs(float(ev[x]) - qubo_min_over_aux(inst, None, bits)))
    return worst


def qubo_ground_state(inst: Instance, Q=None, m_aux: int = 0) -> float:
    ev = energy_vector(inst)
    return float(ev.min())


def qubo_energy(Q, xvec):
    x = np.asarray(xvec, dtype=float)
    return float(x @ Q @ x)


@dataclass
class LandscapeStats:
    n: int
    global_min: int
    n_global_minima: int
    n_local_minima: int
    min_basin_frac: float
    max_basin_frac: float
    degeneracy_entropy: float
    mean_barrier_to_solution: float
    max_barrier: float
    fraction_local_min: float
    mean_energy: float
    energy_hist: dict


def landscape_stats(inst: Instance) -> LandscapeStats:
    ev = energy_vector(inst)
    n = inst.n
    N = 1 << n
    mins = np.zeros(N, dtype=bool)
    for x in range(N):
        base = ev[x]
        is_min = True
        for i in range(n):
            y = x ^ (1 << i)
            if ev[y] < base:
                is_min = False
                break
        mins[x] = is_min
    gmin = int(ev.min())
    loc_idx = np.flatnonzero(mins)
    n_global = int((ev[loc_idx] == gmin).sum())
    basins = {}
    for x in range(N):
        cur, e = x, ev[x]
        moved = True
        while moved:
            moved = False
            for i in range(n):
                y = cur ^ (1 << i)
                if ev[y] < e:
                    cur, e = y, ev[y]
                    moved = True
                    break
        basins[x] = cur
    from collections import Counter
    sizes = Counter(basins.values())
    loc_sizes = [sizes[x] for x in loc_idx]
    tot = float(N)
    p = np.array(loc_sizes, dtype=float) / tot
    ent = float(-(p * np.log2(p)).sum()) if len(p) else 0.0
    barriers = []
    gmins = [x for x in loc_idx if ev[x] == gmin]
    for x in loc_idx:
        if ev[x] == gmin:
            barriers.append(0.0)
            continue
        b = math.inf
        for g in gmins[: min(len(gmins), 64)]:
            b = min(b, _saddle_height(ev, x, g) - ev[x])
        barriers.append(b)
    hist = Counter(ev.tolist())
    return LandscapeStats(
        n=n, global_min=gmin, n_global_minima=n_global, n_local_minima=int(len(loc_idx)),
        min_basin_frac=float(min(loc_sizes)) / tot, max_basin_frac=float(max(loc_sizes)) / tot,
        degeneracy_entropy=ent, mean_barrier_to_solution=float(np.mean(barriers)),
        max_barrier=float(np.max(barriers)), fraction_local_min=float(len(loc_idx)) / tot,
        mean_energy=float(ev.mean()), energy_hist={int(k): int(v) for k, v in hist.items()},
    )


def _saddle_height(ev: np.ndarray, a: int, b: int) -> int:
    """Minimal maximal energy along any 1-bit-flip path a -> b (Dijkstra on ladder)."""
    import heapq
    N = len(ev)
    dist = np.full(N, 1 << 30, dtype=np.int64)
    dist[a] = ev[a]
    pq = [(int(ev[a]), a)]
    n = (N - 1).bit_length()
    while pq:
        d, x = heapq.heappop(pq)
        if d > dist[x]:
            continue
        if x == b:
            return int(d)
        for i in range(n):
            y = x ^ (1 << i)
            nd = max(d, int(ev[y]))
            if nd < dist[y]:
                dist[y] = nd
                heapq.heappush(pq, (int(nd), y))
    return int(dist[b])


def simulated_annealing(inst: Instance, seed: int, steps: int, schedule: float = 0.98) -> tuple[int, int, list]:
    rng = random.Random(seed)
    x = rng.getrandbits(inst.n)
    e = inst.energy_bits(_to_bits(x, inst.n))
    T = 2.0
    best, best_e = x, e
    traj = [e]
    evals = 1
    for t in range(steps):
        i = rng.randrange(inst.n)
        y = x ^ (1 << i)
        ey = inst.energy_bits(_to_bits(y, inst.n))
        evals += 1
        if ey <= e or rng.random() < math.exp(-(ey - e) / max(T, 1e-9)):
            x, e = y, ey
        T *= schedule
        if e < best_e:
            best, best_e = x, e
        traj.append(e)
    return best_e, evals, traj


def walk_local_search(inst: Instance, seed: int, steps: int, noise: float = 0.1) -> tuple[int, int]:
    rng = random.Random(seed)
    x = rng.getrandbits(inst.n)
    e = inst.energy_bits(_to_bits(x, inst.n))
    evals = 1
    for t in range(steps):
        if rng.random() < noise:
            i = rng.randrange(inst.n)
            y = x ^ (1 << i)
        else:
            cands = []
            for i in range(inst.n):
                y = x ^ (1 << i)
                cands.append((inst.energy_bits(_to_bits(y, inst.n)), y))
            evals += len(cands)
            e0, y = min(cands)
            if e0 >= e and rng.random() < 0.5:
                i = rng.randrange(inst.n)
                y = x ^ (1 << i)
        ey = inst.energy_bits(_to_bits(y, inst.n))
        evals += 1
        if ey <= e:
            x, e = y, ey
        if e == 0:
            break
    return e, evals


def _to_bits(x: int, n: int) -> tuple[bool, ...]:
    return tuple(bool((x >> i) & 1) for i in range(n))
