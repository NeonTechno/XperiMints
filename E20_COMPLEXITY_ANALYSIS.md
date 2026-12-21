# E20 Complexity Analysis — T4 Audit and Bounded DP Derivation

**Date:** 2025-12-20
**Purpose:** Formal complexity derivations for the T4 audit and the corrected bounded DP.

---

## 1. The T4 Claim vs. Reality

### 1.1 Original Claim

The T4 implementation (`sat_research/genfunc.py:treewidth_dp_coeffs`) docstring states:

> "Cost ~ 2^{|live|+|open|}"

Where:
- `live` = processed variables sharing a clause with an unprocessed variable
- `open` = partially-processed clauses (satisfaction bits tracked)

Research reports claim this is ~2^treewidth.

### 1.2 Actual Complexity

**Theorem (T4 state space lower bound):** For the star graph S_n with center c and
leaves l₁,...,lₙ₋₁, and elimination order processing leaves before the center,
the T4 DP has Ω(2^(n-1)) states at some step.

**Proof:**
1. The primal graph of S_n is a star, so treewidth = 1.
2. Min-fill eliminates leaves first (each leaf has fill=0; center has fill=C(n-1,2)).
3. After processing k leaves (k < n-1), the center is still unprocessed.
4. Each processed leaf lᵢ shares clause (c, lᵢ) with the unprocessed center c.
5. Therefore, each processed leaf is "live" (shares a clause with an unprocessed variable).
6. |live| = k after processing k leaves.
7. At step n-2 (all leaves except one processed), |live| = n-2.
8. The state space includes all assignments to these n-2 live variables: 2^(n-2) states.
9. Since treewidth = 1, 2^treewidth = 2, but actual states = 2^(n-2).
10. Explosion factor = 2^(n-2) / 2 = 2^(n-3), which is exponential in n. ∎

**Experimental confirmation:**

| n | treewidth | 2^tw | T4 peak states | Explosion |
|---|-----------|------|----------------|-----------|
| 5 | 1 | 2 | 8 | 4× |
| 8 | 1 | 2 | 64 | 32× |
| 10 | 1 | 2 | 256 | 128× |
| 12 | 1 | 2 | 1024 | 512× |
| 15 | 1 | 2 | 8192 | 4096× |
| 20 | 1 | 2 | 262144 | 131072× |

The explosion factor grows as 2^(n-3), matching the theoretical prediction.

### 1.3 Root Cause

The T4 "live" definition is:

```
live_after(step) = {w ∈ processed : ∃ clause C, w ∈ C, ∃u ∈ C, pos[u] > step}
```

This marks w as live if it shares ANY clause with ANY unprocessed variable.

The problem: this definition doesn't account for variable elimination. When we eliminate
variable v, we should SUM over v's values and produce a factor over v's neighbors.
After this, v should be FORGOTTEN — its contribution is absorbed into the factor.

But the T4 implementation keeps v in the "live" set as long as v shares a clause with
an unprocessed variable, even after v has been "eliminated" (its value has been tried
in both branches).

### 1.4 The `open_now` Redundancy

The T4 state also includes `open_now`: satisfaction bits of open clauses.

**Lemma:** For any open clause C at step t, all processed variables of C are live at step t.

**Proof:** Let C be open at step t. Then C has at least one variable u with pos[u] > t
(unprocessed). For any processed variable w ∈ C (pos[w] ≤ t), w shares clause C with u,
and pos[u] > t, so w is live. ∎

**Corollary:** The satisfaction bit of an open clause is determined by the live variable
assignments. The `open_now` component is redundant — it can be computed from `key_live`.

However, this redundancy doesn't cause state explosion by itself (since `open_now` is
determined by `key_live`). The explosion comes from the `key_live` component being too
large on star graphs.

---

## 2. The Corrected Algorithm: Bucket Elimination

### 2.1 Algorithm Description

```
Input: CNF formula F with clauses C₁,...,Cₘ over variables {1,...,n}
Output: Polynomial P_F(z) = Σ_x z^{E_F(x)}

1. Compute elimination order (min-fill) on primal graph
2. Initialize buckets: each clause Cⱼ is a factor fⱼ over scope(Cⱼ)
   fⱼ(x) = z^{[Cⱼ not satisfied by x]}
3. For each variable v in elimination order:
   a. Collect all factors in bucket(v)
   b. If bucket empty: multiply result by 2 (v doesn't appear in any clause)
   c. Otherwise:
      - Compute union scope S = (∪ scopes of factors in bucket(v)) \ {v}
      - For each assignment a to S:
          - For each value b ∈ {False, True}:
              - Multiply all factors in bucket(v) evaluated at (a, v=b)
              - Sum over b
          - Store result as new factor over S
      - Remove consumed factors from all buckets
      - Add new factor to buckets of variables in S
4. Multiply all constant factors to get P_F(z)
```

### 2.2 Complexity Derivation

**Theorem:** Bucket elimination computes P_F(z) in time O(2^(tw+1) · poly(m, n))
where tw is the treewidth upper bound from the min-fill ordering.

**Proof:**
1. At each elimination step for variable v, the new factor's scope S consists of v's
   neighbors that come later in the elimination order (in the filled graph).
2. By the properties of min-fill ordering on a graph with treewidth tw, |S| ≤ tw.
   (More precisely, |S| ≤ tw where tw is the width of the elimination order.)
3. The new factor table has 2^|S| ≤ 2^tw entries.
4. For each entry, we multiply at most m factors (each a polynomial of degree ≤ m)
   and sum over 2 values of v.
5. Polynomial multiplication is O(m²) (convolution of degree-≤m polynomials).
6. Total work per step: O(2^tw · m · m²) = O(2^tw · m³).
7. Total over n steps: O(n · 2^tw · m³) = O(2^tw · poly(m, n)). ∎

### 2.3 State Space Bound

**Theorem:** The peak number of states (factor table entries) in bucket elimination
is at most 2^(tw+1).

**Proof:** At each step, the factor table is over scope S ∪ {v} where |S| ≤ tw.
So the table has 2^(|S|+1) ≤ 2^(tw+1) entries. ∎

### 2.4 Comparison with T4

| Aspect | T4 (original) | Bounded DP (corrected) |
|--------|---------------|------------------------|
| State definition | (live assignments, open clause bits) | Factor table over separator |
| Live set size | Can be Θ(n) on star graphs | ≤ tw (by min-fill property) |
| Peak states | Up to 2^n on star graphs | ≤ 2^(tw+1) |
| Correctness | Exact (matches brute force) | Exact (matches brute force) |
| Claimed bound | ~2^treewidth | ~2^treewidth |
| Actual bound | ~2^(max live set) | ~2^treewidth ✓ |

---

## 3. Structural Parameter Analysis

### 3.1 Primal Treewidth

The correct structural parameter is the **primal treewidth**: the treewidth of the graph
where variables are nodes and edges connect variables appearing together in a clause.

This is because bucket elimination operates on factors over variable scopes, and the
separator size is bounded by the primal treewidth.

### 3.2 Why Not Incidence Treewidth?

The incidence graph is bipartite: variables on one side, clauses on the other, with
edges indicating membership. The incidence treewidth can be larger or smaller than the
primal treewidth depending on the formula.

Bucket elimination uses the primal graph because:
1. Factors are over variable scopes
2. The separator consists of variables, not clauses
3. The min-fill ordering is computed on the primal graph

### 3.3 Clause Arity

Clause arity k does not affect the asymptotic bound:
- Each clause is a factor over ≤ k variables
- Bucket elimination creates factors over separator sets of size ≤ tw
- Multiplying k-ary factors contributes a polynomial factor O(k^m) = poly(m) for fixed k

For 3-SAT (k=3), the polynomial factor is O(m³), which is dominated by the 2^tw term
when tw is large.

### 3.4 The Role of the Elimination Order

The min-fill heuristic produces an elimination order with width tw_ub (an upper bound
on treewidth). The actual treewidth may be smaller, but tw_ub is computable in
polynomial time.

The bounded DP's state space is 2^(tw_ub+1), which is an upper bound on the optimal
2^(tw+1).

---

## 4. Information-Theoretic Perspective

### 4.1 Minimum Information for Future Behavior

**Theorem:** To determine the future behavior of the generating function after eliminating
variables up to step t, it is necessary and sufficient to know the assignment to the
current separator (the scope of the current factor).

**Proof sketch:**
1. The factor over the separator captures all information about eliminated variables'
   influence on future clauses.
2. Two partial assignments that agree on the separator produce the same factor
   (by construction of bucket elimination).
3. Therefore, they have identical future behavior.
4. Conversely, if two assignments differ on the separator, there exists a future
   clause that distinguishes them (otherwise the factor would be the same).

### 4.2 Information Content

The separator has size ≤ tw, so the information content is ≤ tw bits.
This is the minimum worst-case information required.

On specific instance families, less information may suffice:
- Star graph: separator = {center}, so 1 bit suffices (center's value)
- Path graph: separator = {current variable}, so 1 bit suffices
- Grid k×k: separator ≈ k variables, so k bits suffice

### 4.3 Empirical Entropy vs. Worst-Case Bound

The empirical entropy of state distributions may be lower than the worst-case bound
tw bits. For example, on random instances, the factor distributions may be concentrated
on a small subset of the 2^tw possible assignments.

However, the worst-case bound is what matters for complexity theory. An algorithm that
relies on empirical entropy without a worst-case guarantee does not provide a complexity
improvement.

---

## 5. Relationship to Known Results

### 5.1 #SAT on Bounded Treewidth

The bucket elimination algorithm is the standard FPT algorithm for #SAT parameterized
by treewidth. It runs in time O(2^tw · poly(n, m)).

This is a known result (e.g., Darwiche 2001, "Model Counting: A New Strategy Based on
Well-Structured Representations").

### 5.2 The #P-Hardness Barrier

The constant term of P_F(z) is #SAT(F), which is #P-complete. Therefore, any algorithm
that computes all coefficients of P_F(z) must be #P-hard in general.

The bucket elimination algorithm is #P-hard when tw = Ω(n) (as for random 3-SAT at the
phase transition). It is only polynomial-time for bounded-treewidth instances.

### 5.3 Relationship to Lean Formalization

The Lean `Treewidth.lean` formalization defines an unmerged elimination DP:

```
eliminationDP cs fuel R a k =
  ∑ b : Bool, eliminationDP cs fuel (R.erase v) (update a v b) (k + closedViolations ...)
```

This DP sums over b (the eliminated variable's value) at each step, which is the
"proper variable elimination" semantics. However, it doesn't memoize — it explores
all 2^n paths as a tree.

The lemma `eliminationDP_congr_live` proves that the result only depends on the
assignment to `live R`. This means memoization by live assignment WOULD be sound.

But the Lean `live` definition is the SAME as the Python T4's `live_after`:
```
live cs R = {w ∉ R : ∃ c ∈ cs, w ∈ c ∧ ∃ u ∈ c, u ∈ R}
```

So even with memoization by `live R`, the star graph would have 2^(n-1) states!
The Lean formalization has the SAME issue as the Python T4.

**Conclusion:** Both the Python T4 and the Lean elimination DP use an overly
conservative "live" definition. The bucket elimination algorithm uses a DIFFERENT
notion of separator (later neighbors in the filled graph) that achieves 2^tw.

This is a significant finding: the Lean formalization, while proving correctness of
its model, does NOT formalize the efficient 2^tw algorithm. A new Lean module would
be needed to formalize bucket elimination properly.

---

## 6. Summary of Complexity Claims

| Claim | Status | Evidence |
|-------|--------|----------|
| T4 achieves ~2^treewidth | **REFUTED** | Star graphs: 2^(n-1) states at tw=1 |
| T4 is exact | **CONFIRMED** | Matches brute force on all tests |
| Bounded DP achieves ~2^treewidth | **CONFIRMED** | Peak states ≤ 2^(tw+1) on all families |
| Bounded DP is exact | **CONFIRMED** | Matches brute force on 100+ instances |
| Primal treewidth is correct parameter | **CONFIRMED** | State space = 2^|scope|, |scope| ≤ tw+1 |
| Clause arity affects asymptotic bound | **REFUTED** | Only polynomial factor |
| Incidence treewidth is correct parameter | **REFUTED** | Primal treewidth is the right one |

---

## 7. Open Questions

1. **Lean formalization of bucket elimination:** The current Lean `Treewidth.lean`
   uses a different (inefficient) semantics. A new module formalizing bucket elimination
   with the 2^tw bound is needed.

2. **Tighter treewidth bounds:** The min-fill heuristic gives an upper bound tw_ub.
   Exact treewidth computation is NP-hard but feasible for small n.

3. **Empirical vs. worst-case state counts:** Can we prove tighter bounds on specific
   instance families (e.g., random bounded-treewidth formulas)?

4. **Connection to BDD width:** The E10 experiment showed BDD width tracks n − tw.
   Is there a direct relationship between bucket elimination state counts and BDD width?

5. **Lower bounds:** Can we prove that 2^tw is optimal (i.e., no algorithm can do
   better than 2^tw in the worst case)? This would require complexity-theoretic
   lower bounds beyond current proof technology.
