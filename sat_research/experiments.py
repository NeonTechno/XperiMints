"""All experiments. Run: python3 -m sat_research.experiments [--quick]"""
from __future__ import annotations

import itertools
import math
import random
import sys
import time

import numpy as np

from .instances import (Instance, FAMILIES, random_ksat, planted_ksat, phase_transition,
                        low_treewidth, regular_degree, xor_chain_3sat, equivalence_chain,
                        pigeonhole, tseitin_pair, unique_sat_small, enumerate_solutions, solve)
from .geometry import geometry_report, spectral_distance, signed_incidence_matrix
from .qubo import (energy_vector, landscape_stats, simulated_annealing, walk_local_search,
                   ising_couplings, qubo_from_gadget, verify_qubo_gadget, check_gadget)
from .transforms import run_transform_suite, monotone_argument, transform_outputs, f_from_ev
from .genfunc import (brute_force_coeffs, mobius_coeffs, treewidth_dp_coeffs,
                      constant_term_via_inclusion_exclusion)
from .fourier import fourier_report, walsh_hadamard
from .quantum import simulate_grover, simulate_qaoa, cv_encoding_precision
from .effective_dimension import dimension_report
from .runner import write_csv, to_row, fit_scaling, plot_lines

SEEDS = [11, 23, 37, 49, 53]
QUICK = "--quick" in sys.argv


def log(msg):
    print(f"[{time.strftime('%H:%M:%S')}] {msg}", flush=True)


def exp_e01_ground_truth():
    rows = []
    fams = list(FAMILIES.items())
    for fam, fn in fams:
        for n in ([8, 10, 12] if QUICK else [8, 10, 12, 14, 16]):
            for seed in SEEDS[:2]:
                inst = solve(fn(n, seed), count=(n <= 12))
                rows.append(to_row(inst) | {"runtime_status": "ok"})
    for n in ([8, 10] if QUICK else [8, 10, 12, 14, 16, 18, 20]):
        for seed in SEEDS[:2]:
            u = unique_sat_small(n, seed)
            if u:
                rows.append(to_row(u) | {"runtime_status": "ok"})
    for ratio in ([4.0, 4.267] if QUICK else [3.0, 3.5, 4.0, 4.267, 4.5, 5.0]):
        for n in ([10, 14] if QUICK else [10, 14, 18, 22]):
            inst = solve(phase_transition(n, ratio, 7), count=(n <= 14))
            rows.append(to_row(inst) | {"runtime_status": "ok", "ratio": ratio})
    write_csv("e01_ground_truth.csv", rows)
    log(f"E01 ground truth: {len(rows)} instances")


def exp_e02_spectra():
    rows = []
    for n in ([8, 12] if QUICK else [8, 12, 16, 20]):
        for seed in SEEDS[:2]:
            for fam in ["random", "planted", "low_treewidth", "regular",
                        "xor_chain", "equiv_chain", "equiv_chain_unsat"]:
                inst = solve(FAMILIES[fam](n, seed))
                rep = geometry_report(inst)
                rows.append({
                    "name": inst.name, "family": fam, "n": n, "m": rep.m,
                    "status": inst.status,
                    "spectral_radius": rep.primal["spectral_radius"],
                    "algebraic_connectivity": rep.primal["algebraic_connectivity"],
                    "lap_gap": rep.primal["lap_gap"],
                    "max_degree": rep.primal["max_degree"],
                    "triangles": rep.primal["triangles"],
                    "n_communities": rep.primal["n_communities"],
                    "modularity": rep.primal["modularity"],
                    "incidence_radius": rep.incidence["spectral_radius"],
                    "signed_rank": rep.incidence["signed_rank"],
                    "treewidth_ub": rep.widths["treewidth_minfill_ub"],
                })
    write_csv("e02_spectra.csv", rows)
    log(f"E02 spectra: {len(rows)} rows")


def exp_e03_gauge_pairs():
    rows = []
    for n in ([6, 9] if QUICK else [6, 9, 12, 15, 18, 24]):
        a, b = tseitin_pair(n, 101)
        solve(a, count=(n <= 12)); solve(b, count=(n <= 12))
        ra, rb = geometry_report(a), geometry_report(b)
        d = spectral_distance(ra, rb)
        A1, A2 = signed_incidence_matrix(a), signed_incidence_matrix(b)
        s1 = np.sort(np.linalg.svd(A1, compute_uv=False))
        s2 = np.sort(np.linalg.svd(A2, compute_uv=False))
        rows.append({"n": n, "sat_status": a.status, "unsat_status": b.status,
                     "primal_adj_l2": d.get("primal_adj_eigs_top_l2"),
                     "primal_lap_l2": d.get("primal_lap_eigs_l2"),
                     "incidence_adj_l2": d.get("incidence_adj_eigs_top_l2"),
                     "incidence_lap_l2": d.get("incidence_lap_eigs_l2"),
                     "signed_sv_l2": float(np.linalg.norm(s1 - s2)),
                     "tw_a": ra.widths["treewidth_minfill_ub"],
                     "solver_decides": True})
    for n in ([8, 12] if QUICK else [8, 12, 16]):
        s1 = solve(random_ksat(n, int(4.2 * n), 5))
        while s1.status != "SAT":
            s1 = solve(random_ksat(n, int(4.2 * n), s1.seed + 1))
        u1 = solve(xor_chain_3sat(max(6, n // 2), 5, parity=2))
        r1, r2 = geometry_report(s1), geometry_report(u1)
        rows.append({"n": n, "sat_status": "SAT", "unsat_status": u1.status,
                     "primal_adj_l2": spectral_distance(r1, r2).get("primal_adj_eigs_top_l2"),
                     "note": "unmatched random pair for contrast"})
    write_csv("e03_gauge_pairs.csv", rows)
    log(f"E03 gauge pairs: {len(rows)} rows")


def exp_e04_landscape():
    rows = []
    for fam in ["random", "planted", "low_treewidth", "regular", "equiv_chain", "xor_chain"]:
        for n in ([6, 7] if QUICK else [6, 7, 8]):
            for seed in SEEDS[:2]:
                inst = solve(FAMILIES[fam](n, seed))
                if inst.n > 10:
                    continue
                st = landscape_stats(inst)
                rows.append({"name": inst.name, "family": fam, "n": inst.n,
                             "m": len(inst.clauses), "status": inst.status,
                             **{k: v for k, v in st.__dict__.items() if k != "energy_hist"}})
    write_csv("e04_landscape.csv", rows)
    log(f"E04 landscape: {len(rows)} rows")


def exp_e05_optimizers():
    rows = []
    budget = 400 if QUICK else 2000
    for fam in ["random", "planted", "regular", "xor_chain"]:
        for n in ([8, 10, 12] if QUICK else [8, 12, 16, 20, 24]):
            for seed in SEEDS[:3]:
                inst = solve(FAMILIES[fam](n, seed))
                e_sa, evals_sa, _ = simulated_annealing(inst, seed, budget)
                e_ls, evals_ls = walk_local_search(inst, seed, budget)
                rows.append({"family": fam, "n": inst.n, "m": len(inst.clauses),
                             "status": inst.status, "seed": seed,
                             "sa_final_energy": e_sa, "sa_success": int(e_sa == 0),
                             "sa_evals": evals_sa,
                             "ls_final_energy": e_ls, "ls_success": int(e_ls == 0),
                             "ls_evals": evals_ls})
    write_csv("e05_optimizers.csv", rows)
    log(f"E05 optimizers: {len(rows)} rows")


def exp_e06_transforms():
    rows = []
    for fam in ["random", "planted", "low_treewidth", "equiv_chain", "xor_chain"]:
        for n in ([6, 8] if QUICK else [6, 8, 10]):
            for seed in SEEDS[:2]:
                inst = solve(FAMILIES[fam](n, seed))
                for tr in run_transform_suite(inst):
                    rows.append({"family": fam, "n": inst.n, "seed": seed,
                                 "status": inst.status, "transform": tr.name,
                                 "preserves_argmin_E": tr.preserves_argmin_E,
                                 "preserves_argmax_f": tr.preserves_argmax_f,
                                 "min_value": tr.min_value, "argmin_count": tr.argmin_count})
    checks = monotone_argument()
    rows.append({"family": "META", "n": 0, "seed": 0, "status": "-",
                 "transform": "monotone_argument_2000_random_vectors",
                 "preserves_argmin_E": all(checks.values()),
                 "preserves_argmax_f": None, "min_value": None, "argmin_count": None})
    write_csv("e06_transforms.csv", rows)
    log(f"E06 transforms: {len(rows)} rows; monotone checks: {checks}")


def exp_e07_genfunc():
    rows = []
    for fam in ["random", "low_treewidth", "regular", "equiv_chain", "xor_chain"]:
        for n in ([6, 8, 10] if QUICK else [6, 8, 10, 12, 14, 16, 18, 20]):
            for seed in SEEDS[:2]:
                inst = solve(FAMILIES[fam](n, seed))
                r_dp = treewidth_dp_coeffs(inst)
                row = {"family": fam, "n": inst.n, "m": r_dp.m, "status": inst.status,
                       "seed": seed, "dp_seconds": r_dp.seconds,
                       "dp_peak_states": r_dp.peak_states, "dp_nsat": r_dp.nsat}
                r_bf = brute_force_coeffs(inst) if inst.n <= 16 else None
                if r_bf:
                    L = max(len(r_bf.coeffs), len(r_dp.coeffs))
                    a = r_bf.coeffs + [0] * (L - len(r_bf.coeffs))
                    b = r_dp.coeffs + [0] * (L - len(r_dp.coeffs))
                    row["brute_seconds"] = r_bf.seconds
                    row["brute_nsat"] = r_bf.nsat
                    row["agree"] = int(a == b)
                r_mo = mobius_coeffs(inst)
                if r_mo:
                    L = max(len(r_mo.coeffs), len(r_dp.coeffs))
                    a = r_mo.coeffs + [0] * (L - len(r_mo.coeffs))
                    b = r_dp.coeffs + [0] * (L - len(r_dp.coeffs))
                    row["mobius_seconds"] = r_mo.seconds
                    row["mobius_nsat"] = r_mo.nsat
                    row["mobius_agree"] = int(a == b)
                rows.append(row)
    write_csv("e07_genfunc.csv", rows)
    log(f"E07 genfunc: {len(rows)} rows")


def exp_e08_fourier():
    rows = []
    for fam in ["random", "planted", "low_treewidth", "regular", "equiv_chain",
                "equiv_chain_unsat", "xor_chain"]:
        for n in ([8, 10, 12] if QUICK else [8, 10, 12, 14, 16, 18, 20]):
            for seed in SEEDS[:2]:
                inst = solve(FAMILIES[fam](n, seed))
                fr = fourier_report(inst)
                if fr is None:
                    continue
                rows.append(to_row(fr) | {"seed": seed})
    write_csv("e08_fourier.csv", rows)
    log(f"E08 Fourier: {len(rows)} rows")


def exp_e09_quantum():
    rows = []
    for n in ([8, 10, 12] if QUICK else [8, 10, 12, 14, 16, 18, 20, 22, 24]):
        for seed in SEEDS[:2]:
            inst = solve(random_ksat(n, int(4.2 * n), seed), count=(n <= 12))
            g = simulate_grover(inst)
            if g:
                rows.append({"method": "grover_exact_sim", "family": "random",
                             "n": n, "seed": seed, "status": inst.status,
                             "nsol": g.nsol, "optimal_iters": g.optimal_iters,
                             "success": g.success_after_optimal,
                             "classical_expected": g.classical_expected_queries,
                             "quantum_queries": g.quantum_expected_queries})
    for n in ([6, 8, 10] if QUICK else [6, 8, 10, 12]):
        for seed in SEEDS[:2]:
            inst = solve(random_ksat(n, int(4.2 * n), seed))
            q1 = simulate_qaoa(inst, depth=1)
            q2 = simulate_qaoa(inst, depth=2, grid=8)
            for q in (q1, q2):
                rows.append({"method": f"qaoa_p{q.depth}", "family": "random",
                             "n": n, "seed": seed, "status": inst.status,
                             "best_expectation": q.best_expectation,
                             "approx_ratio": q.approx_ratio,
                             "best_sample_prob": q.best_sample_prob,
                             "evals": q.evals})
    for n in ([6, 8, 10, 12] if QUICK else [6, 8, 10, 12, 16, 20, 24, 28, 32]):
        for eps in (1e-3, 1e-6):
            info = cv_encoding_precision(n, eps, dynamic_range=4 * n)
            rows.append({"method": "cv_bosonic_encoding", "family": "analysis",
                         "n": info["n_bits"], "epsilon": eps,
                         "codewords": info["codewords"],
                         "mean_photon_number_bound": info["mean_photon_number_bound"]})
    write_csv("e09_quantum.csv", rows)
    log(f"E09 quantum: {len(rows)} rows")


def exp_e10_effective_dimension():
    rows = []
    for fam in ["random", "planted", "low_treewidth", "regular", "equiv_chain", "xor_chain"]:
        for n in ([8, 10, 12] if QUICK else [8, 10, 12, 14, 16, 18]):
            for seed in SEEDS[:2]:
                inst = solve(FAMILIES[fam](n, seed))
                r = dimension_report(inst)
                rows.append(to_row(r) | {"seed": seed})
    write_csv("e10_effective_dimension.csv", rows)
    log(f"E10 effective dimension: {len(rows)} rows")


def exp_e11_adversarial():
    rows = []
    # 1. phase-transition sweep
    for n in ([10, 12] if QUICK else [10, 12, 14, 16]):
        for r in np.linspace(3.0, 6.0, 7 if QUICK else 13):
            for seed in SEEDS[:2]:
                inst = solve(phase_transition(n, float(r), seed))
                rows.append({"attack": "phase_transition", "n": n, "ratio": float(r),
                             "seed": seed, "status": inst.status})
    # 2. unique-SAT attack on optimizers
    n = 10 if QUICK else 12
    u = unique_sat_small(n, 3)
    if u:
        e_sa, _, _ = simulated_annealing(u, 1, 4000)
        e_ls, _ = walk_local_search(u, 1, 4000)
        rows.append({"attack": "unique_sat", "n": u.n, "m": len(u.clauses),
                     "status": "SAT", "nsol": 1,
                     "sa_final_energy": e_sa, "sa_success": int(e_sa == 0),
                     "ls_final_energy": e_ls, "ls_success": int(e_ls == 0)})
    # 3. expander attack on treewidth compression
    for n in ([10, 12] if QUICK else [10, 12, 14, 16, 18]):
        inst = solve(regular_degree(n, 6, 5))
        r = dimension_report(inst)
        rows.append({"attack": "expander_regular_degree", "n": n,
                     "treewidth_ub": r.treewidth_ub, "dp_width": r.bdd_width,
                     "frontier": r.frontier_width, "status": inst.status})
    # 4. deceptive UNSAT with easy spectrum (xor chain UNSAT, treewidth 1)
    for n in ([8, 12] if QUICK else [8, 12, 16, 20]):
        inst = solve(xor_chain_3sat(n, 9, parity=2))
        rep = geometry_report(inst)
        rows.append({"attack": "xor_chain_unsat_low_treewidth", "n": n,
                     "status": inst.status, "treewidth_ub": rep.widths["treewidth_minfill_ub"],
                     "algebraic_connectivity": rep.primal["algebraic_connectivity"]})
    # 5. symmetric pigeonhole attack
    for pigeons in ([4, 5] if QUICK else [4, 5, 6, 7]):
        inst = solve(pigeonhole(pigeons, 9, holes=3))
        rep = geometry_report(inst)
        rows.append({"attack": "pigeonhole", "pigeons": pigeons, "n": inst.n,
                     "m": len(inst.clauses), "status": inst.status,
                     "treewidth_ub": rep.widths["treewidth_minfill_ub"]})
    write_csv("e11_adversarial.csv", rows)
    log(f"E11 adversarial: {len(rows)} rows")


def exp_e12_verification():
    """Independent cross-checks with Z3 and exhaustive enumeration."""
    import z3
    rows = []
    ok_all = True
    for trial in range(30 if QUICK else 100):
        n = random.Random(trial).randint(4, 9)
        m = random.Random(trial + 100).randint(n, int(5 * n))
        inst = random_ksat(n, m, trial)
        s = z3.Solver()
        xs = [z3.Bool(f"x{i}") for i in range(n)]
        for cl in inst.clauses:
            s.add(z3.Or([xs[abs(l) - 1] if l > 0 else z3.Not(xs[abs(l) - 1]) for l in cl]))
        z3_sat = s.check() == z3.sat
        pysat_inst = solve(inst)
        agree = (z3_sat == (pysat_inst.status == "SAT"))
        ok_all &= agree
        rows.append({"trial": trial, "n": n, "m": m, "z3": z3_sat,
                     "glucose": pysat_inst.status == "SAT", "agree": agree})
    g_ok = check_gadget()
    rows.append({"trial": "gadget_identity", "n": 0, "m": 0, "z3": g_ok,
                 "glucose": g_ok, "agree": g_ok})
    ok_all &= g_ok
    write_csv("e12_verification.csv", rows)
    log(f"E12 verification: {len(rows)} checks, all agree = {ok_all}")


def exp_e13_figures():
    import csv
    def load(name):
        with open(f"datasets/{name}") as f:
            return list(csv.DictReader(f))

    # Fourier sparsity growth
    rows = load("e08_fourier.csv")
    series = {}
    for fam in sorted({r["family"] for r in rows}):
        xs, ys = [], []
        for r in rows:
            if r["family"] == fam:
                xs.append(int(r["n"]))
                ys.append(int(r["f_sparsity"]))
        if xs:
            agg = {}
            for x, y in zip(xs, ys):
                agg.setdefault(x, []).append(y)
            series[fam] = (sorted(agg), [np.mean(agg[x]) for x in sorted(agg)])
    plot_lines(series, "Fourier sparsity of f_F vs n", "n", "sparsity (mean over seeds)",
               "e08_fourier_sparsity.png")

    # GenFunc DP scaling
    rows = load("e07_genfunc.csv")
    series = {}
    for fam in sorted({r["family"] for r in rows}):
        agg = {}
        for r in rows:
            if r["family"] == fam and r.get("dp_seconds"):
                agg.setdefault(int(r["n"]), []).append(float(r["dp_seconds"]))
        if agg:
            series[fam] = (sorted(agg), [np.mean(agg[x]) for x in sorted(agg)])
    plot_lines(series, "Generating-function treewidth-DP runtime", "n", "seconds",
               "e07_genfunc_dp.png")

    # Effective dimension
    rows = load("e10_effective_dimension.csv")
    series = {}
    for key in ("treewidth_ub", "bdd_width", "fourier_sparsity"):
        for fam in sorted({r["family"] for r in rows}):
            agg = {}
            for r in rows:
                if r["family"] == fam and r.get(key) not in ("", None):
                    agg.setdefault(int(r["n"]), []).append(float(r[key]))
            if agg:
                series[f"{key}:{fam}"] = (sorted(agg), [np.mean(agg[x]) for x in sorted(agg)])
    plot_lines(series, "Effective-dimension measures by family", "n", "measure value",
               "e10_effective_dimension.png", logy=True)

    # Optimizer success rates
    rows = load("e05_optimizers.csv")
    series = {}
    for fam in sorted({r["family"] for r in rows}):
        agg = {}
        for r in rows:
            if r["family"] == fam:
                agg.setdefault(int(r["n"]), []).append(int(r["sa_success"]))
        if agg:
            series[f"SA:{fam}"] = (sorted(agg), [np.mean(agg[x]) for x in sorted(agg)])
    plot_lines(series, "Simulated annealing success rate (fixed budget)", "n",
               "success fraction", "e05_sa_success.png", logy=False)
    log("E13 figures written")


# ------------------------------------------------- E14: alternative logical laws
def exp_e14_alt_laws():
    from .alt_laws import evaluate_environment as ev_env
    from . import quantum as Q
    rows = []
    for fam in ["random", "planted", "low_treewidth", "equiv_chain", "equiv_chain_unsat",
                "xor_chain", "pigeonhole"]:
        for n in ([6, 8] if QUICK else [6, 8, 10, 12]):
            for seed in SEEDS[:2]:
                inst = solve(FAMILIES[fam](n, seed))
                for env in ("boolean", "kleene3", "lukasiewicz", "probabilistic",
                            "reversible"):
                    row = to_row(ev_env(inst, env)) | {"seed": seed}
                    rows.append(row)
    unitarity = Q.mixer_unitarity_check()
    for r in unitarity:
        rows.append(r | {"family": "verification", "status": "check",
                         "environment": "mixer_unitarity", "name": "U_B(beta)"})
    write_csv("e14_alt_laws.csv", rows)
    log(f"E14 alt laws: {len(rows)} rows; unitarity all passed = "
        f"{all(r['passed'] for r in unitarity)}")


# ------------------------------------------------ E15: embeddings and invariants
def exp_e15_embeddings():
    from .embeddings import (sat_region_stats, lp_relaxation_demo, isometry_check,
                             gradient_flow_navigation, invariant_separability_study,
                             sublevel_betti0)
    rows = []
    for fam in ["random", "planted", "low_treewidth", "regular", "equiv_chain",
                "equiv_chain_unsat", "xor_chain", "pigeonhole"]:
        for n in ([6, 8] if QUICK else [6, 8, 10, 12]):
            for seed in SEEDS[:2]:
                inst = solve(FAMILIES[fam](n, seed))
                if inst.n > 16:  # xor_chain doubles n; 2^n enumeration below caps out
                    continue
                st = sat_region_stats(inst)
                lp = lp_relaxation_demo(inst)
                iso = isometry_check(inst, embed_dim=min(2 * inst.n, 16), seed=seed)
                nav = gradient_flow_navigation(inst, starts=8, steps=60, seed=seed)
                b0 = sublevel_betti0(inst, threshold=2)
                rows.append({
                    "family": fam, "n": inst.n, "m": len(inst.clauses),
                    "status": inst.status, "seed": seed,
                    "n_sat": st.n_sat if st else None,
                    "sat_fraction": st.fraction if st else None,
                    "n_components": st.n_components if st else None,
                    "boundary_edges": st.boundary_edges if st else None,
                    "lp_trivially_feasible": lp["lp_trivially_feasible"],
                    "isometry_error": iso["isometry_error"],
                    "nav_successes": nav["successes"],
                    "nav_best_rounded_energy": nav["best_rounded_energy"],
                    "betti0_sublevel2": b0,
                })
    train, test = [], []
    for seed in SEEDS[:2]:
        for n in [8, 10]:
            for ratio in [3.0, 3.5, 4.0, 4.3, 4.6, 5.0]:
                train.append(solve(phase_transition(n, ratio, seed)))
    for seed in [101, 103, 107]:
        for n in [10, 12]:
            for ratio in [3.0, 3.5, 4.0, 4.3, 4.6, 5.0]:
                test.append(solve(phase_transition(n, ratio, seed)))
    for fam in ["equiv_chain_unsat", "pigeonhole", "xor_chain"]:
        for n in [8, 10]:
            test.append(solve(FAMILIES[fam](n, 11)))
    study = invariant_separability_study(train, test)
    rows.append({"family": "separability_study", "n": None, "m": None, "status": None,
                 "seed": None, "n_sat": None, "sat_fraction": None, "n_components": None,
                 "boundary_edges": None, "lp_trivially_feasible": None,
                 "isometry_error": None, "nav_successes": None,
                 "nav_best_rounded_energy": None, "betti0_sublevel2": None,
                 **study})
    write_csv("e15_embeddings.csv", rows)
    log(f"E15 embeddings: {len(rows)} rows; invariant classifier heldout accuracy = "
        f"{study['heldout_accuracy']:.3f}")


# ------------------------------------------- E16: cross-environmental pipeline
EXP_E16_ENVS = ["B_boolean", "Q_qubo_gadget", "I_ising_cubic", "A_analog_gradient_flow",
                "G_grover", "QAOA_p1_standard_mixer", "CW_quantum_walk",
                "CV_bosonic_bound", "F_lukasiewicz_fuzzy", "K_kleene3"]


def exp_e16_pipeline():
    from .pipeline import run_pipeline
    rows = []
    skipped = []
    for fam in ["random", "planted", "low_treewidth", "equiv_chain", "equiv_chain_unsat",
                "xor_chain", "pigeonhole"]:
        for n in [6, 7, 8]:
            for seed in SEEDS[:2]:
                inst = solve(FAMILIES[fam](n, seed))
                if inst.n > 24:
                    skipped.append(f"{fam}/n={n} (effective vars={inst.n})")
                    continue
                for row in run_pipeline(inst, seed=seed, sa_steps=800):
                    rows.append(row)
    write_csv("e16_pipeline.csv", rows)
    if skipped:
        log(f"E16 skipped instances beyond the 2^n enumeration cap (n<=24): "
            + "; ".join(skipped))
    wins = {}
    for r in rows:
        k = r["environment"]
        a, b = wins.get(k, (0, 0))
        wins[k] = (a + int(r["decoded_verified"] == 1), b + 1)
    log(f"E16 pipeline: {len(rows)} rows; verified-rate by environment: "
        + ", ".join(f"{k}={v[0]}/{v[1]}" for k, v in sorted(wins.items())))


# --------------------------------------- E17: phase transitions under perturbation
def exp_e17_phases():
    from .phases import loopy_bp, bp_decimation, walksat, mixed_environment
    rows = []
    ratios = ([3.5, 4.267, 5.0] if QUICK else [3.0, 3.5, 4.0, 4.267, 4.5, 5.0])
    for ratio in ratios:
        for n in ([10, 12] if QUICK else [10, 12, 14]):
            for seed in SEEDS[:2]:
                inst = solve(phase_transition(n, ratio, seed))
                beliefs, bp = loopy_bp(inst, max_iters=500)
                dec = bp_decimation(inst, max_rounds=inst.n)
                ws_s, ws_flips = walksat(inst, seed=seed, max_flips=400, max_tries=3)
                rows.append({
                    "family": "phase_transition", "ratio": ratio, "n": inst.n,
                    "m": len(inst.clauses), "status": inst.status, "seed": seed,
                    "bp_converged": bp.converged, "bp_iterations": bp.iterations,
                    "bp_max_marginal_error": bp.max_marginal_error,
                    "decimation_success": dec.decimation_success,
                    "decimation_energy": dec.decimation_energy,
                    "walksat_success": ws_s, "walksat_flips": ws_flips,
                })
    for mu in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0]:
        for seed in SEEDS[:2]:
            inst = solve(mixed_environment(10, 42, mu, seed))
            _, bp = loopy_bp(inst, max_iters=500)
            dec = bp_decimation(inst, max_rounds=inst.n)
            ws_s, _ = walksat(inst, seed=seed, max_flips=400, max_tries=3)
            rows.append({
                "family": "mixed_environment", "ratio": mu, "n": inst.n,
                "m": len(inst.clauses), "status": inst.status, "seed": seed,
                "bp_converged": bp.converged, "bp_iterations": bp.iterations,
                "bp_max_marginal_error": bp.max_marginal_error,
                "decimation_success": dec.decimation_success,
                "decimation_energy": dec.decimation_energy,
                "walksat_success": ws_s, "walksat_flips": None,
            })
    write_csv("e17_phases.csv", rows)
    log(f"E17 phases: {len(rows)} rows")


# --------------------------------- E18: complex functions / functional composition
def exp_e18_complex_func():
    from .complex_func import (root_multiplicity_identity_check,
                               numerical_root_multiplicity, walsh_parseval_check,
                               functional_composition_zero_set)
    rows = []
    for fam in ["random", "planted", "low_treewidth", "regular", "equiv_chain",
                "equiv_chain_unsat", "xor_chain", "pigeonhole"]:
        for n in ([6, 8] if QUICK else [6, 8, 10, 12]):
            for seed in SEEDS[:2]:
                inst = solve(FAMILIES[fam](n, seed))
                if inst.n > 16:  # exact 2^n coefficient enumeration below caps out
                    continue
                r = root_multiplicity_identity_check(inst)
                num = numerical_root_multiplicity(inst)
                w = walsh_parseval_check(inst)
                z = functional_composition_zero_set(inst)
                rows.append({
                    "family": fam, "n": inst.n, "m": len(inst.clauses),
                    "status": inst.status, "seed": seed,
                    "e_min": r["e_min"], "Q0": r["Q0"],
                    "root_identity_holds": r["identity_holds"],
                    "sat_iff_emin_zero": r["sat_iff_emin_zero"],
                    "eps_needed_for_multiplicity": num["eps_needed_to_read_multiplicity"],
                    "parseval_indicator_error": w.get("parseval_indicator_error"),
                    "parseval_energy_error": w.get("parseval_energy_error"),
                    "indicator_sparsity": w.get("indicator_sparsity"),
                    "energy_sparsity": w.get("energy_sparsity"),
                    **z,
                })
    write_csv("e18_complex_func.csv", rows)
    ok = all(r["root_identity_holds"] for r in rows if r["family"] != "verification")
    log(f"E18 complex func: {len(rows)} rows; root-multiplicity identity holds = {ok}")


# --------------------------- E19: signed-incidence rank separator (shared-dummy encodings)
def exp_e19_gauge_rank():
    from .gauge_rank import (rank_report, null_vector_from_assignment,
                             full_functional_battery, compare_pair, gf2_rank)
    from .geometry import signed_incidence_matrix
    import numpy as np

    rows = []
    separations = {"rank_real": 0, "rank_gf2": 0, "total_pairs": 0}
    null_vector_verified = 0
    null_vector_failed = 0

    # --- Part 1: gauge pairs (tseitin_pair) at scale ---
    sizes = [6, 9, 12, 15, 18, 20, 24, 30] if not QUICK else [6, 9, 12]
    for n in sizes:
        for seed in ([101, 202, 303] if not QUICK else [101]):
            a, b = tseitin_pair(n, seed)
            solve(a); solve(b)
            ra = rank_report(a)
            rb = rank_report(b)
            cmp = compare_pair(ra, rb)
            separations["total_pairs"] += 1
            if cmp["rank_real_separates"]:
                separations["rank_real"] += 1
            if cmp["rank_gf2_separates"]:
                separations["rank_gf2"] += 1

            # Verify null vector construction for SAT instance
            y = null_vector_from_assignment(a)
            if y is not None:
                null_vector_verified += 1
            else:
                null_vector_failed += 1

            rows.append({
                "pair_type": "tseitin_gauge", "n": n, "seed": seed,
                "sat_status": a.status, "unsat_status": b.status,
                "sat_rank_real": ra.rank_real, "unsat_rank_real": rb.rank_real,
                "sat_rank_gf2": ra.rank_gf2, "unsat_rank_gf2": rb.rank_gf2,
                "n_cols": ra.n_cols,
                "sat_deficient": ra.rank_deficient, "unsat_deficient": rb.rank_deficient,
                "rank_real_separates": cmp["rank_real_separates"],
                "rank_gf2_separates": cmp["rank_gf2_separates"],
                "deficiency_pattern_matches": cmp["deficiency_pattern_matches"],
                "null_vector_verified": y is not None,
            })

    # --- Part 2: equivalence chains (same shared-dummy encoding) ---
    for n in ([6, 9, 12] if not QUICK else [6, 9]):
        for seed in ([11, 23, 37] if not QUICK else [11]):
            a = solve(equivalence_chain(n, seed, force_inequality=False))
            b = solve(equivalence_chain(n, seed, force_inequality=True))
            ra, rb = rank_report(a), rank_report(b)
            cmp = compare_pair(ra, rb)
            separations["total_pairs"] += 1
            if cmp["rank_real_separates"]:
                separations["rank_real"] += 1
            if cmp["rank_gf2_separates"]:
                separations["rank_gf2"] += 1
            rows.append({
                "pair_type": "equiv_chain", "n": n, "seed": seed,
                "sat_status": a.status, "unsat_status": b.status,
                "sat_rank_real": ra.rank_real, "unsat_rank_real": rb.rank_real,
                "sat_rank_gf2": ra.rank_gf2, "unsat_rank_gf2": rb.rank_gf2,
                "n_cols": ra.n_cols,
                "sat_deficient": ra.rank_deficient, "unsat_deficient": rb.rank_deficient,
                "rank_real_separates": cmp["rank_real_separates"],
                "rank_gf2_separates": cmp["rank_gf2_separates"],
                "deficiency_pattern_matches": cmp["deficiency_pattern_matches"],
                "null_vector_verified": null_vector_from_assignment(a) is not None,
            })

    # --- Part 3: negative controls (families where separation should FAIL) ---
    # Random 3-SAT: all full rank regardless of status
    for n in ([8, 12] if not QUICK else [8]):
        for seed in ([11, 23] if not QUICK else [11]):
            for ratio in [3.0, 4.26, 5.5]:
                inst = solve(random_ksat(n, int(ratio * n), seed))
                r = rank_report(inst)
                rows.append({
                    "pair_type": "random_control", "n": n, "seed": seed,
                    "sat_status": inst.status, "unsat_status": "",
                    "sat_rank_real": r.rank_real, "unsat_rank_real": "",
                    "sat_rank_gf2": r.rank_gf2, "unsat_rank_gf2": "",
                    "n_cols": r.n_cols,
                    "sat_deficient": r.rank_deficient, "unsat_deficient": "",
                    "rank_real_separates": "", "rank_gf2_separates": "",
                    "deficiency_pattern_matches": "",
                    "null_vector_verified": null_vector_from_assignment(inst) is not None,
                })

    # XOR chains (per-gate aux, NOT shared dummy): both full rank
    for n in ([8, 12] if not QUICK else [8]):
        for parity, label in [(0, "sat"), (2, "unsat")]:
            inst = solve(xor_chain_3sat(n, 9, parity=parity))
            r = rank_report(inst)
            rows.append({
                "pair_type": f"xor_chain_{label}_control", "n": n, "seed": 9,
                "sat_status": inst.status, "unsat_status": "",
                "sat_rank_real": r.rank_real, "unsat_rank_real": "",
                "sat_rank_gf2": r.rank_gf2, "unsat_rank_gf2": "",
                "n_cols": r.n_cols,
                "sat_deficient": r.rank_deficient, "unsat_deficient": "",
                "rank_real_separates": "", "rank_gf2_separates": "",
                "deficiency_pattern_matches": "",
                "null_vector_verified": null_vector_from_assignment(inst) is not None,
            })

    write_csv("e19_gauge_rank.csv", rows)

    total = separations["total_pairs"]
    log(f"E19 gauge rank: {len(rows)} rows; "
        f"rank_real separates {separations['rank_real']}/{total} pairs; "
        f"rank_gf2 separates {separations['rank_gf2']}/{total} pairs; "
        f"null vectors verified {null_vector_verified}, failed {null_vector_failed}")


EXPERIMENTS = [
    ("E01", exp_e01_ground_truth), ("E02", exp_e02_spectra), ("E03", exp_e03_gauge_pairs),
    ("E04", exp_e04_landscape), ("E05", exp_e05_optimizers), ("E06", exp_e06_transforms),
    ("E07", exp_e07_genfunc), ("E08", exp_e08_fourier), ("E09", exp_e09_quantum),
    ("E10", exp_e10_effective_dimension), ("E11", exp_e11_adversarial),
    ("E12", exp_e12_verification), ("E13", exp_e13_figures),
    ("E14", exp_e14_alt_laws), ("E15", exp_e15_embeddings), ("E16", exp_e16_pipeline),
    ("E17", exp_e17_phases), ("E18", exp_e18_complex_func),
    ("E19", exp_e19_gauge_rank),
]


def main():
    only = [a for a in sys.argv[1:] if not a.startswith("--")]
    for name, fn in EXPERIMENTS:
        if only and name not in only:
            continue
        t0 = time.perf_counter()
        fn()
        log(f"{name} done in {time.perf_counter() - t0:.1f}s")


if __name__ == "__main__":
    main()
