"""Bounded-state dynamic programming for the SAT generating function P_F(z).

This module implements PROPER variable elimination (bucket elimination) for computing
all coefficients of P_F(z) = sum_x z^{E_F(x)}, where E_F(x) counts violated clauses.

Unlike the original T4 implementation in `genfunc.py` (which keeps all processed
variables that share a clause with any unprocessed variable "live"), this implementation
sums over each eliminated variable and FORGETS it, producing a factor over only the
separator (later neighbors in the filled graph). This achieves the claimed complexity
~2^treewidth.

Key properties:
  1. Computes an elimination ordering via min-fill heuristic
  2. At each step, the active boundary is the set of later neighbors of the eliminated
     variable in the filled (chordal) graph
  3. Partial configurations are represented canonically as assignment tuples over the
     current factor scope
  4. Equivalent states are merged by summing over the eliminated variable
  5. Exact polynomial coefficients are preserved (integer arithmetic)
  6. Empty clauses contribute a constant offset (handled separately)
  7. Duplicate clauses retain multiplicity (each clause is a separate factor)
  8. Contradictory literals are handled naturally (a clause with x and ¬x is a tautology)
  9. Returns the complete energy histogram
 10. Tracks peak state counts and memory usage

Complexity: O(2^tw * poly(m, n)) where tw is the treewidth upper bound from the
min-fill ordering. The state space at each step is 2^|scope| where |scope| ≤ tw+1.

The correct structural parameter is the PRIMAL treewidth (treewidth of the graph where
variables are nodes and edges connect variables appearing together in a clause).
"""
from __future__ import annotations

import itertools
import time
from dataclasses import dataclass, field

from .instances import Instance
from .geometry import primal_graph, min_fill_order


@dataclass
class BoundedDPResult:
    method: str
    n: int
    m: int
    coeffs: list[int]
    nsat: int
    seconds: float
    peak_states: int = 0
    peak_scope_size: int = 0
    treewidth_ub: int = 0
    exact: bool = True
    stats: dict = field(default_factory=dict)


def _multiply_polys(p1: dict[int, int], p2: dict[int, int]) -> dict[int, int]:
    """Multiply two polynomials represented as dicts {degree: coefficient}."""
    result: dict[int, int] = {}
    for d1, c1 in p1.items():
        for d2, c2 in p2.items():
            result[d1 + d2] = result.get(d1 + d2, 0) + c1 * c2
    return result


def _add_polys(p1: dict[int, int], p2: dict[int, int]) -> dict[int, int]:
    """Add two polynomials."""
    result = dict(p1)
    for d, c in p2.items():
        result[d] = result.get(d, 0) + c
    return result


def _scale_poly(p: dict[int, int], factor: int) -> dict[int, int]:
    """Scale a polynomial by a constant."""
    return {d: c * factor for d, c in p.items()}


def _factor_from_clause(clause: list[int], scope: list[int]) -> tuple[list[int], dict[tuple, dict[int, int]]]:
    """Create a factor for a single clause over the given scope."""
    table: dict[tuple, dict[int, int]] = {}
    for assign_tuple in itertools.product([False, True], repeat=len(scope)):
        assign = dict(zip(scope, assign_tuple))
        satisfied = any(assign[abs(l)] == (l > 0) for l in clause)
        if satisfied:
            table[assign_tuple] = {0: 1}
        else:
            table[assign_tuple] = {1: 1}
    return (scope, table)


def bounded_dp_coeffs(inst: Instance) -> BoundedDPResult:
    """Compute all coefficients of P_F(z) via proper variable elimination (bucket elimination).

    Each clause is a factor. Variables are eliminated in min-fill order. When eliminating
    v, all factors involving v are multiplied together and summed over v's values,
    producing a new factor over the remaining variables in those factors' scopes.
    The new factor is added to the buckets of variables in its scope.

    Variables that appear in no clause contribute a factor of 2 (both values valid).

    The state space at each step is bounded by 2^(treewidth+1).
    """
    t0 = time.perf_counter()
    n = inst.n
    m = len(inst.clauses)
    
    # Handle empty clauses as constant offset
    empty_violations = sum(1 for cl in inst.clauses if not cl)
    
    if n == 0:
        coeffs = [0] * (m + 1)
        coeffs[empty_violations] = 1
        return BoundedDPResult(
            "bounded_dp", n, m, coeffs, 1 if empty_violations == 0 else 0,
            time.perf_counter() - t0, peak_states=1, peak_scope_size=0, treewidth_ub=0,
            stats={"empty_violations": empty_violations},
        )
    
    # Compute elimination order and treewidth upper bound
    pg = primal_graph(inst)
    order, width = min_fill_order(pg)
    pos = {v: i for i, v in enumerate(order)}
    
    # Each factor has a unique ID. We track factors in buckets by ID.
    # factor_id -> (scope, table)
    factors: dict[int, tuple[list[int], dict[tuple, dict[int, int]]]] = {}
    next_factor_id = 0
    
    # Buckets: variable -> set of factor IDs
    buckets: dict[int, set[int]] = {v: set() for v in range(1, n + 1)}
    
    # Initialize: each non-empty clause is a factor
    for cl in inst.clauses:
        if not cl:
            continue
        scope = sorted(set(abs(l) for l in cl))
        factor_id = next_factor_id
        next_factor_id += 1
        factors[factor_id] = _factor_from_clause(cl, scope)
        for v in scope:
            buckets[v].add(factor_id)
    
    peak_states = 1
    peak_scope_size = 0
    constant_poly: dict[int, int] = {0: 1}
    
    # Process variables in elimination order
    for v in order:
        factor_ids = set(buckets[v])  # Copy to avoid modification during iteration
        
        if not factor_ids:
            # Variable v appears in no factor: both values are valid, contributes factor of 2
            constant_poly = _scale_poly(constant_poly, 2)
            continue
        
        # Compute union scope of all factors involving v
        union_scope: set[int] = set()
        for fid in factor_ids:
            scope, _ = factors[fid]
            union_scope.update(scope)
        union_scope.discard(v)
        new_scope = sorted(union_scope)
        
        peak_scope_size = max(peak_scope_size, len(new_scope) + 1)
        
        # Build the new factor table
        new_table: dict[tuple, dict[int, int]] = {}
        
        for new_assign_tuple in itertools.product([False, True], repeat=len(new_scope)):
            new_assign = dict(zip(new_scope, new_assign_tuple))
            total: dict[int, int] = {}
            
            # Sum over v's values
            for v_val in (False, True):
                full_assign = dict(new_assign)
                full_assign[v] = v_val
                
                # Multiply all factors involving v
                prod: dict[int, int] = {0: 1}
                for fid in factor_ids:
                    scope, table = factors[fid]
                    factor_assign = tuple(full_assign[u] for u in scope)
                    factor_poly = table[factor_assign]
                    prod = _multiply_polys(prod, factor_poly)
                
                total = _add_polys(total, prod)
            
            new_table[new_assign_tuple] = total
        
        peak_states = max(peak_states, len(new_table))
        
        # Remove consumed factors from ALL buckets
        for fid in factor_ids:
            scope, _ = factors[fid]
            for u in scope:
                buckets[u].discard(fid)
            del factors[fid]
        
        # Add the new factor (if non-constant)
        if new_scope:
            new_fid = next_factor_id
            next_factor_id += 1
            factors[new_fid] = (new_scope, new_table)
            for u in new_scope:
                buckets[u].add(new_fid)
        else:
            # Constant factor: multiply into running result
            const_poly = new_table[()]
            constant_poly = _multiply_polys(constant_poly, const_poly)
    
    # Add empty clause violations as constant offset
    if empty_violations > 0:
        shifted: dict[int, int] = {}
        for d, c in constant_poly.items():
            shifted[d + empty_violations] = shifted.get(d + empty_violations, 0) + c
        constant_poly = shifted
    
    # Convert to coefficient list
    max_deg = max(constant_poly.keys()) if constant_poly else 0
    coeffs = [constant_poly.get(j, 0) for j in range(max_deg + 1)]
    while len(coeffs) < m + 1:
        coeffs.append(0)
    
    nsat = coeffs[0] if coeffs else 0
    
    return BoundedDPResult(
        "bounded_dp", n, m, coeffs, nsat,
        time.perf_counter() - t0,
        peak_states=peak_states,
        peak_scope_size=peak_scope_size,
        treewidth_ub=width,
        exact=True,
        stats={
            "empty_violations": empty_violations,
            "order": order,
        },
    )


def bounded_dp_sat(inst: Instance) -> tuple[bool, int, float, int]:
    """Decision version: check satisfiability via bounded DP.

    Only tracks whether coefficient 0 > 0. Uses AND for factor multiplication,
    OR for summing over eliminated variable.
    """
    t0 = time.perf_counter()
    n = inst.n
    
    empty_violations = sum(1 for cl in inst.clauses if not cl)
    if empty_violations > 0:
        return (False, 1, time.perf_counter() - t0, 0)
    
    if n == 0:
        return (True, 1, time.perf_counter() - t0, 0)
    
    pg = primal_graph(inst)
    order, width = min_fill_order(pg)
    
    # For decision: factors map assignment -> bool (satisfiable)
    factors: dict[int, tuple[list[int], dict[tuple, bool]]] = {}
    next_factor_id = 0
    buckets: dict[int, set[int]] = {v: set() for v in range(1, n + 1)}
    
    for cl in inst.clauses:
        if not cl:
            continue
        scope = sorted(set(abs(l) for l in cl))
        table: dict[tuple, bool] = {}
        for assign_tuple in itertools.product([False, True], repeat=len(scope)):
            assign = dict(zip(scope, assign_tuple))
            table[assign_tuple] = any(assign[abs(l)] == (l > 0) for l in cl)
        fid = next_factor_id
        next_factor_id += 1
        factors[fid] = (scope, table)
        for v in scope:
            buckets[v].add(fid)
    
    peak_states = 1
    constant_sat = True
    
    for v in order:
        factor_ids = set(buckets[v])  # Copy to avoid modification during iteration
        
        if not factor_ids:
            # Variable not in any clause: doesn't affect satisfiability
            continue
        
        union_scope: set[int] = set()
        for fid in factor_ids:
            scope, _ = factors[fid]
            union_scope.update(scope)
        union_scope.discard(v)
        new_scope = sorted(union_scope)
        
        new_table: dict[tuple, bool] = {}
        for new_assign_tuple in itertools.product([False, True], repeat=len(new_scope)):
            new_assign = dict(zip(new_scope, new_assign_tuple))
            sat = False
            for v_val in (False, True):
                full_assign = dict(new_assign)
                full_assign[v] = v_val
                all_sat = True
                for fid in factor_ids:
                    scope, table = factors[fid]
                    factor_assign = tuple(full_assign[u] for u in scope)
                    if not table[factor_assign]:
                        all_sat = False
                        break
                if all_sat:
                    sat = True
                    break
            new_table[new_assign_tuple] = sat
        
        peak_states = max(peak_states, len(new_table))
        
        # Remove consumed factors
        for fid in factor_ids:
            scope, _ = factors[fid]
            for u in scope:
                buckets[u].discard(fid)
            del factors[fid]
        
        if new_scope:
            new_fid = next_factor_id
            next_factor_id += 1
            factors[new_fid] = (new_scope, new_table)
            for u in new_scope:
                buckets[u].add(new_fid)
        else:
            constant_sat = constant_sat and new_table[()]
    
    return (constant_sat, peak_states, time.perf_counter() - t0, width)
