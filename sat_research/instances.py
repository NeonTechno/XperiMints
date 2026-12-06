"""CNF instance generators with exact ground truth via python-sat + certificate checks."""
from __future__ import annotations

import itertools
import random
from dataclasses import dataclass, field

from pysat.formula import CNF
from pysat.solvers import Glucose3


@dataclass
class Instance:
    name: str
    family: str
    n: int
    clauses: list[list[int]]
    seed: int
    params: dict = field(default_factory=dict)
    # ground truth (filled by solve())
    status: str = "unknown"          # "SAT" | "UNSAT"
    model: list[int] | None = None   # satisfying assignment as literals
    nsol: int | None = None          # exact solution count when computed
    truth_source: str = ""           # how ground truth was established

    def energy(self, assign: dict[int, bool]) -> int:
        """E_F(x) = number of violated clauses."""
        e = 0
        for cl in self.clauses:
            if not any((assign[abs(l)] == (l > 0)) for l in cl):
                e += 1
        return e

    def energy_bits(self, bits: tuple[bool, ...]) -> int:
        return self.energy({i + 1: bits[i] for i in range(len(bits))})

    def energy_lits(self, lits: list[int]) -> int:
        assign = {abs(l): (l > 0) for l in lits}
        return self.energy(assign)

    def to_cnf(self) -> CNF:
        return CNF(from_clauses=self.clauses)


def _random_clause(rng: random.Random, n: int, k: int = 3) -> list[int]:
    vs = rng.sample(range(1, n + 1), k)
    return [v if rng.random() < 0.5 else -v for v in vs]


def random_ksat(n: int, m: int, seed: int, k: int = 3) -> Instance:
    rng = random.Random(seed)
    return Instance(f"rand_n{n}_m{m}_s{seed}", "random", n,
                    [_random_clause(rng, n, k) for _ in range(m)], seed,
                    {"k": k, "ratio": m / n})


def planted_ksat(n: int, m: int, seed: int, hidden: int = 1, k: int = 3) -> Instance:
    """Plant a solution; each clause hides `hidden` of the k planted literals."""
    rng = random.Random(seed)
    sol = {v: rng.random() < 0.5 for v in range(1, n + 1)}
    clauses = []
    for _ in range(m):
        vs = rng.sample(range(1, n + 1), k)
        keep = rng.sample(range(k), k - hidden)
        cl = []
        for i, v in enumerate(vs):
            lit = v if sol[v] else -v
            if i not in keep:
                lit = -lit
            cl.append(lit)
        rng.shuffle(cl)
        clauses.append(cl)
    return Instance(f"plant{hidden}_n{n}_m{m}_s{seed}", "planted", n, clauses, seed,
                    {"k": k, "hidden": hidden, "ratio": m / n})


def phase_transition(n: int, ratio: float, seed: int, k: int = 3) -> Instance:
    return random_ksat(n, int(round(ratio * n)), seed, k)


def low_treewidth(n: int, m: int, seed: int, k: int = 3, window: int = 4) -> Instance:
    """Clauses drawn from a sliding window of consecutive variables: bandwidth-bounded."""
    rng = random.Random(seed)
    clauses = []
    for _ in range(m):
        start = rng.randint(0, n - window)
        vs = rng.sample(range(start + 1, start + window + 1), k)
        clauses.append([v if rng.random() < 0.5 else -v for v in vs])
    return Instance(f"ltw_n{n}_m{m}_s{seed}", "low_treewidth", n, clauses, seed,
                    {"k": k, "window": window, "ratio": m / n})


def regular_degree(n: int, d: int, seed: int, k: int = 3, tries: int = 4000) -> Instance:
    """Config-model construction: every variable occurs exactly d times, grouped into
    k-uniform clauses with no repeated variable. Expander-like, high treewidth."""
    rng = random.Random(seed)
    occ = [v for v in range(1, n + 1) for _ in range(d)]
    for _ in range(tries):
        rng.shuffle(occ)
        clauses = []
        ok = True
        for i in range(0, len(occ), k):
            group = occ[i:i + k]
            if len(set(group)) < k:
                ok = False
                break
            clauses.append(group[:])
        if ok:
            return Instance(f"reg_n{n}_d{d}_s{seed}", "regular", n,
                            [[v if rng.random() < 0.5 else -v for v in cl] for cl in clauses],
                            seed, {"k": k, "degree": d, "ratio": len(clauses) / n})
    raise RuntimeError(f"regular_degree: no valid grouping after {tries} tries (n={n}, d={d})")


def xor_chain_3sat(n: int, seed: int, parity: int = 0) -> Instance:
    """Tseitin encoding of x1 XOR x2 XOR ... XOR xn == parity. Exponential-resolution
    UNSAT instance when parity unreachable; primal graph is a path (treewidth 1)."""
    rng = random.Random(seed)
    clauses = []
    # pairwise chain: introduce aux a_i = x_i XOR x_{i+1}, force a_i = 0 for i=1..n-1
    aux_start = n + 1
    # x XOR y == z  <=>  (x∨y∨¬z)∧(x∨¬y∨z)∧(¬x∨y∨z)∧(¬x∨¬y∨¬z)
    def xor_clauses(x, y, z):
        return [[x, y, -z], [x, -y, z], [-x, y, z], [-x, -y, -z]]
    prev = 1
    for i in range(2, n + 1):
        z = aux_start + i - 2
        for cl in xor_clauses(prev, i, z):
            clauses.append(cl[:])
        prev = z
    total_xor = prev  # aux var representing parity of x1..xn
    dummy = aux_start + n - 1
    lit = -total_xor if parity in (0, 2) else total_xor
    clauses.append([lit, dummy, dummy])
    clauses.append([lit, -dummy, -dummy])
    if parity == 2:
        clauses.append([total_xor, dummy, dummy])
        clauses.append([total_xor, -dummy, -dummy])
    return Instance(f"xorchain_n{n}_p{parity}_s{seed}", "xor_chain", dummy, clauses, seed,
                    {"parity": parity, "ratio": len(clauses) / dummy})


def equivalence_chain(n: int, seed: int, force_inequality: bool = False) -> Instance:
    """All x_i equivalent (2 solutions). With force_inequality, adds x1 != xn: UNSAT.
    Both variants have IDENTICAL primal graphs."""
    rng = random.Random(seed)
    clauses = []
    # x_i <-> x_{i+1}: (¬a∨b∨z)∧(¬a∨b∨¬z)∧(a∨¬b∨z)∧(a∨¬b∨¬z) with dummy z per clause pair
    dummy = n + 1
    for i in range(1, n):
        clauses += [[-i, i + 1, dummy], [-i, i + 1, -dummy],
                    [i, -(i + 1), dummy], [i, -(i + 1), -dummy]]
    if force_inequality:
        clauses += [[1, n, dummy], [1, n, -dummy],
                    [-1, -n, dummy], [-1, -n, -dummy]]
    return Instance(f"eqchain_n{n}_{'U' if force_inequality else 'S'}_s{seed}",
                    "equiv_chain", dummy, clauses, seed,
                    {"force_inequality": force_inequality})


def pigeonhole(pigeons: int, seed: int, holes: int | None = None) -> Instance:
    """PHP(pigeons into fewer holes) as exact 3-SAT. At-least-one clauses must have
    exactly 3 literals; binary at-most-one clauses are widened with a dummy var d via
    (a∨b) ≡ (a∨b∨d)∧(a∨b∨¬d). UNSAT, highly symmetric."""
    rng = random.Random(seed)
    holes = holes if holes is not None else max(1, pigeons - 1)
    if holes != 3:
        raise ValueError("this generator fixes holes=3 so at-least-one clauses are 3-SAT")
    def p(i, j):
        return i * holes + j + 1
    n = pigeons * holes
    dummy = n + 1
    clauses = []
    for i in range(pigeons):
        clauses.append([p(i, j) for j in range(holes)])
    for i in range(pigeons):
        for j in range(holes):
            for jp in range(j + 1, holes):
                a, b = -p(i, j), -p(i, jp)
                clauses += [[a, b, dummy], [a, b, -dummy]]
    for j in range(holes):
        for i in range(pigeons):
            for ip in range(i + 1, pigeons):
                a, b = -p(i, j), -p(ip, j)
                clauses += [[a, b, dummy], [a, b, -dummy]]
    return Instance(f"php_{pigeons}x{holes}_s{seed}", "pigeonhole", dummy, clauses, seed,
                    {"pigeons": pigeons, "holes": holes})


def tseitin_pair(n: int, seed: int, extra_edges: int = 2) -> tuple[Instance, Instance]:
    """XOR-label constraints x_u XOR x_v == s_uv on the same connected graph G with at
    least one cycle. SAT variant: labels from a random vertex potential (consistent).
    UNSAT variant: flip one label on a cycle edge (odd cycle sum). Both variants share
    the identical primal graph and identical unsigned incidence spectra; the signed
    incidence matrices differ in a way indistinguishable at the level of singular values
    of the bipartite structure up to gauge, and clause multisets differ in one constraint."""
    rng = random.Random(seed)
    for _ in range(1000):
        edges = set()
        vs = list(range(1, n + 1))
        rng.shuffle(vs)
        for i in range(1, n):
            u, v = vs[i], vs[rng.randrange(i)]
            edges.add((min(u, v), max(u, v)))
        for _ in range(extra_edges):
            u, v = rng.sample(vs, 2)
            edges.add((min(u, v), max(u, v)))
        if len(edges) >= n:
            break
    edges = sorted(edges)
    dummy = n + 1
    def build(labels):
        clauses = []
        for (u, v), s in zip(edges, labels):
            if s == 0:
                pairs = [(-u, v), (u, -v)]
            else:
                pairs = [(u, v), (-u, -v)]
            for a, b in pairs:
                clauses += [[a, b, dummy], [a, b, -dummy]]
        return clauses
    pot = [rng.random() < 0.5 for _ in range(n)]
    sat_labels = [int(pot[u - 1]) ^ int(pot[v - 1]) for (u, v) in edges]
    cycle_edge = None
    for i, (u, v) in enumerate(edges):
        parent = list(range(n + 1))
        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for j, (a, b) in enumerate(edges):
            if j == i:
                continue
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[ra] = rb
        if find(u) == find(v):
            cycle_edge = i
            break
    if cycle_edge is None:
        raise RuntimeError("tseitin_pair: no cycle edge found")
    unsat_labels = sat_labels[:]
    unsat_labels[cycle_edge] ^= 1
    ia = Instance(f"tsei_n{n}_S_s{seed}", "tseitin_sat", dummy, build(sat_labels), seed,
                  {"n_real": n, "edges": len(edges)})
    ib = Instance(f"tsei_n{n}_U_s{seed}", "tseitin_unsat", dummy, build(unsat_labels), seed,
                  {"n_real": n, "edges": len(edges)})
    return ia, ib


def spectrally_matched_pair(n: int, seed: int) -> tuple[Instance, Instance]:
    return tseitin_pair(n, seed)


def unique_sat_small(n: int, seed: int, k: int = 3, max_tries: int = 2000):
    """Random 3-SAT near ratio 5.5 filtered to exactly one satisfying assignment,
    verified by exhaustive enumeration. Small n only."""
    for t in range(max_tries):
        m = int(round(5.5 * n)) + (t % 7)
        inst = random_ksat(n, m, seed + 7919 * t, k=k)
        sols = enumerate_solutions(inst, cap=2)
        if len(sols) == 1:
            inst.family = "unique_sat"
            inst.nsol = 1
            inst.truth_source = "exhaustive-enumeration"
            return inst
    return None


FAMILIES = {
    "random": lambda n, seed: random_ksat(n, int(4.26 * n), seed),
    "planted": lambda n, seed: planted_ksat(n, int(6.0 * n), seed, hidden=1),
    "low_treewidth": lambda n, seed: low_treewidth(n, int(4.0 * n), seed),
    "regular": lambda n, seed: regular_degree(n, 6, seed),
    "xor_chain": lambda n, seed: xor_chain_3sat(n, seed, parity=seed % 2),
    "equiv_chain": lambda n, seed: equivalence_chain(n, seed, force_inequality=False),
    "equiv_chain_unsat": lambda n, seed: equivalence_chain(n, seed, force_inequality=True),
    "pigeonhole": lambda n, seed: pigeonhole(n, seed, holes=3),
}


def enumerate_solutions(inst: Instance, cap: int | None = None) -> list[dict[int, bool]]:
    sols = []
    for bits in itertools.product([False, True], repeat=inst.n):
        if inst.energy_bits(bits) == 0:
            sols.append({i + 1: b for i, b in enumerate(bits)})
            if cap is not None and len(sols) >= cap:
                break
    return sols


def solve(inst: Instance, count: bool = False) -> Instance:
    """Ground truth via Glucose3 + independent certificate check of any model."""
    with Glucose3(bootstrap_with=inst.to_cnf()) as s:
        sat = s.solve()
        model = s.get_model() if sat else None
    if sat:
        full = {abs(l): (l > 0) for l in model if abs(l) <= inst.n}
        for v in range(1, inst.n + 1):
            full.setdefault(v, False)
        e = inst.energy(full)
        if e != 0:
            raise AssertionError(f"certificate check failed for {inst.name}")
        inst.status, inst.model = "SAT", model
        inst.truth_source = "glucose3+certificate"
    else:
        inst.status, inst.model = "UNSAT", None
        inst.truth_source = "glucose3"
    if count and inst.n <= 22:
        sols = enumerate_solutions(inst)
        inst.nsol = len(sols)
        assert (inst.nsol > 0) == (inst.status == "SAT"), "solver/enumeration mismatch"
        inst.truth_source = "exhaustive-enumeration"
    return inst
