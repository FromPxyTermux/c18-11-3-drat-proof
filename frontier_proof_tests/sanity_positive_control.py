#!/usr/bin/env python3
"""
Independent positive controls + bug-free verification of covering_prover.py:
1. Verify build_phi_ext (Enc A and Enc B) returns SAT + brute-force-verified covering
   on a guaranteed-SAT small exact covering:
     - C(7, 4, 2) = 5 (link (6, 3, 1, 2) -> free=3)
     - C(9, 6, 3) = 4 (link (8, 5, 2, 2) -> free=2)
     - C(10, 6, 3) = 6 (extract true link from a known/SAT covering!)
2. Verify C(31, 21, 4) L=10 (r=6, orbit 0) and C(33, 25, 5) L=10 (r=7, orbit 0)
   NO-SYMBREAK raw definition (Enc A, no sym break, NO extra degree constraint except total deg>=r?
   actually wait: test BOTH with and without extra degree constraint!).
3. Test timed positive controls at L=12 (and L=13) for C(31, 21, 4) and C(33, 25, 5)
   both extending orbit 0 AND unconstrained (direct L=12 covering).
"""

from __future__ import annotations

import itertools
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from covering_prover import (
    CADICAL_BIN,
    build_phi_ext,
    decode_ext_solution,
    parse_links_file,
    run_cadical_and_drat_trim,
    schonheim,
    verify_covering_bruteforce,
)


def parse_cadical_model(stdout: str) -> list[int]:
    m = []
    for line in stdout.splitlines():
        if line.startswith("v "):
            m.extend(int(x) for x in line[2:].split() if x != "0")
    return m


def run_cadical_timed(cnf: CNF, cnf_path: Path, timeout_sec: int = 25):
    cnf.to_file(str(cnf_path))
    t0 = time.time()
    try:
        proc = subprocess.run(
            [CADICAL_BIN, str(cnf_path)],
            capture_output=True, text=True, timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired:
        return "TIMEOUT", None, round(time.time() - t0, 3)
    dt = round(time.time() - t0, 3)
    if proc.returncode == 10:
        return "SAT", parse_cadical_model(proc.stdout), dt
    if proc.returncode == 20:
        return "UNSAT", None, dt
    raise RuntimeError(f"cadical exit {proc.returncode}")


def check_known_exact_positive_control(v: int, k: int, t: int, L: int, blocks: list[list[int]]):
    """Given a known valid (v,k,t)-covering of size L, extract a min-degree point's link, run build_phi_ext A & B."""
    ok, uncov = verify_covering_bruteforce(v, k, t, blocks)
    assert ok, f"Given covering invalid: uncov={uncov}"
    # Find min-degree point p0
    degs = [sum(1 for b in blocks if p in b) for p in range(v)]
    p0 = min(range(v), key=lambda p: degs[p])
    r = degs[p0]
    inc_blks = [j for j, b in enumerate(blocks) if p0 in b]
    # Build complement mask counts on other points
    counts: dict[int, int] = {}
    for p in range(v):
        if p == p0:
            continue
        mk = 0
        for idx, j in enumerate(inc_blks):
            if p not in blocks[j]:
                mk |= (1 << idx)
        counts[mk] = counts.get(mk, 0) + 1
    cls = sorted(counts.items())
    # Test build_phi_ext A & B (note: with use_sym_break=True! MUST be SAT since blocks is a valid extension!)
    out = {}
    for enc in ("A", "B"):
        cnf, X, n_unc, ng = build_phi_ext(v, k, t, L, r, cls, encoder=enc, use_sym_break=True)
        with Cadical195(bootstrap_with=cnf.clauses) as sv:
            sat = sv.solve()
            assert sat, f"BUG! build_phi_ext enc{enc} returned UNSAT on known-SAT covering ({v},{k},{t}) L={L} r={r}!"
            sol_blks = decode_ext_solution(v, r, L, cls, X, sv.get_model())
            ok2, uncov2 = verify_covering_bruteforce(v, k, t, sol_blks)
            assert ok2, f"BUG! decoded covering invalid: uncov={uncov2}"
            out[enc] = {"status": "SAT", "verified": ok2, "r": r, "uncov_tsets": n_unc}
    print(f"  [PASS] Positive control ({v},{k},{t}) L={L} r={r}: A & B SAT + brute-force verified!")
    return out


def check_c33_25_5_raw_no_symbreak():
    """
    Also verify C(33,25,5) L=10 r=7 and C(31,21,4) L=10 r=6 WITHOUT symmetry breaking AND
    checking ONLY: each free block has size k, and every uncovered t-subset is covered!
    Wait: notice if we omit row degree >= r, that's STRICTLY WEAKER (even stronger refutation if UNSAT!).
    """
    res = {}
    for name, v, k, t, L, r, lfile in [
        ("c33_25_5_L10_weakened", 33, 25, 5, 10, 7, HERE / "links_32_24_4_7.txt"),
        ("c31_21_4_L10_weakened", 31, 21, 4, 10, 6, HERE / "links_30_20_3_6.txt"),
    ]:
        cls = parse_links_file(lfile, r, v - 1, k - 1, t - 1)[0]
        cnf, X, n_unc, ng = build_phi_ext(v, k, t, L, r, cls, encoder="A", use_sym_break=False)
        cnf_p = Path("/tmp") / f"{name}.cnf"
        st, _, dt = run_cadical_timed(cnf, cnf_p, timeout_sec=30)
        print(f"  [{name} (no symbreak)] {st} ({dt}s) vars={cnf.nv} clauses={len(cnf.clauses)}")
        res[name] = {"status": st, "time": dt}
    return res


def check_known_L12_constructions():
    """Check if C(31,21,4) and C(33,25,5) have explicit L=12 coverings via pure Turan / complement-mask SAT."""
    res = {}
    for (v, k, t, L, r_min_hint) in [(31, 21, 4, 12, 8), (33, 25, 5, 12, 9)]:
        # Wait: in (33,25,5) L=12, avg deg = 12*25/33 = 9.09! Try min_deg = 9 (max_zero = 3)
        # No, actually for Turán coverings of (v, k, t) with L blocks:
        # partition v into t+1 parts of balanced sizes?
        # Wait: for (33,25,5): 33 = 8+8+8+9? Wait, if 12 blocks miss 8 each, disjoint groups of 8? No:
        # Try 3 blocks each missing group A (8), 3 missing B (8)... that's 4 groups -> bad if 1 pt in each + 1 anywhere.
        # Actually use exact CaDiCaL with 20s timeout on direct (v,k,t,L) with balanced max_zero!
        max_z = L - r_min_hint
        pool = IDPool()
        cnf = CNF()
        Z = [[pool.id(f"Z_{q}_{j}") for j in range(L)] for q in range(v)]
        for j in range(L):
            cnf.extend(CardEnc.equals([Z[q][j] for q in range(v)], k, vpool=pool, encoding=EncType.seqcounter).clauses)
        for q in range(v):
            cnf.extend(CardEnc.atleast(Z[q], r_min_hint, vpool=pool, encoding=EncType.seqcounter).clauses)
        for tup in itertools.combinations(range(v), t):
            cov = []
            for j in range(L):
                a = pool.id(f"c_{tup}_{j}")
                for q in tup:
                    cnf.append([-a, Z[q][j]])
                cov.append(a)
            cnf.append(cov)
        st, model, dt = run_cadical_timed(cnf, Path(tempfile.gettempdir()) / f"pos_{v}_{k}_{t}_L{L}.cnf", timeout_sec=20)
        if st == "SAT":
            pos = {lit for lit in model if lit > 0}
            blks = [[q for q in range(v) if Z[q][j] in pos] for j in range(L)]
            ok, uncov = verify_covering_bruteforce(v, k, t, blks)
            print(f"  [Direct ({v},{k},{t}) L={L} min_deg={r_min_hint}] SAT verified={ok} uncov={uncov} ({dt}s)")
            res[f"{v}_{k}_{t}_L{L}"] = {"status": "SAT", "verified": ok, "time": dt}
        else:
            print(f"  [Direct ({v},{k},{t}) L={L} min_deg={r_min_hint}] {st} ({dt}s)")
            res[f"{v}_{k}_{t}_L{L}"] = {"status": st, "time": dt}

    # Also test C(33,25,5) L=12 extending orbit 0 (r=7) and L=13 extending orbit 0 (r=7)
    for (v, k, t, L, r, lfile) in [
        (33, 25, 5, 12, 7, HERE / "links_32_24_4_7.txt"),
        (33, 25, 5, 13, 7, HERE / "links_32_24_4_7.txt"),
        (31, 21, 4, 12, 6, HERE / "links_30_20_3_6.txt"),
        (31, 21, 4, 13, 6, HERE / "links_30_20_3_6.txt"),
    ]:
        cls = parse_links_file(lfile, r, v - 1, k - 1, t - 1)[0]
        cnf, X, n_unc, ng = build_phi_ext(v, k, t, L, r, cls, encoder="A", use_sym_break=True)
        st, model, dt = run_cadical_timed(cnf, Path(tempfile.gettempdir()) / f"posext_{v}_{k}_{t}_L{L}.cnf", timeout_sec=20)
        if st == "SAT":
            blks = decode_ext_solution(v, r, L, cls, X, model)
            ok, uncov = verify_covering_bruteforce(v, k, t, blks)
            print(f"  [Ext ({v},{k},{t}) L={L} r={r} orbit0] SAT verified={ok} uncov={uncov} ({dt}s)")
            res[f"ext_{v}_{k}_{t}_L{L}"] = {"status": "SAT", "verified": ok, "time": dt}
        else:
            print(f"  [Ext ({v},{k},{t}) L={L} r={r} orbit0] {st} ({dt}s)")
            res[f"ext_{v}_{k}_{t}_L{L}"] = {"status": st, "time": dt}
    return res


def main():
    report = {}
    print("=== [1] Known-exact positive controls for build_phi_ext (Enc A & B) ===")
    # C(7,4,2) = 5: Schönheim ceil(7/4 * ceil(6/3)) = ceil(7/4 * 2) = 4, actually C(7,4,2) = 5
    # Valid 5-block (7,4,2)-covering (check!): complement triples missing every pair?
    # Take {0,1,2,3}, {0,1,4,5}, {2,3,4,5}, {0,2,4,6}, {1,3,5,6} (check all 21 pairs: {0,6}? {0,2,4,6}; {1,6}? {1,3,5,6}; {2,6},{3,6},{4,6},{5,6} yes!)
    cov_7_4_2 = [[0,1,2,3],[0,1,4,5],[2,3,4,5],[0,2,4,6],[1,3,5,6]]
    report["pos_7_4_2_L5"] = check_known_exact_positive_control(7, 4, 2, 5, cov_7_4_2)
    # Wait: test C(18,11,3)=10 from the repo itself if a valid covering exists, OR generate C(11,7,3)=6 via PySAT!
    # C(9,6,3) = 4: complement 3-sets partition {0..8} into 3 disjoint triples {0,1,2},{3,4,5},{6,7,8}, 4th block arbitrary e.g. {0,3,6}? Wait: 3 triples -> any 3 points from 3 triples missed by all 3! So 4 blocks? C(9,6,3) = 7!
    # Use small exact C(8,5,3) via fast CaDiCaL: Schönheim ceil(8/5 * ceil(7/4 * ceil(6/3))) = ceil(8/5 * 4) = 7. Let's solve (8,5,3,7) -> if SAT check positive control!
    for (v, k, t, L) in [(8, 5, 3, 8), (11, 7, 3, 6), (12, 8, 4, 8)]:
        pool = IDPool()
        cnf = CNF()
        Z = [[pool.id(f"Z_{q}_{j}") for j in range(L)] for q in range(v)]
        for j in range(L):
            cnf.extend(CardEnc.equals([Z[q][j] for q in range(v)], k, vpool=pool, encoding=EncType.seqcounter).clauses)
        for tup in itertools.combinations(range(v), t):
            cov = []
            for j in range(L):
                a = pool.id(f"c_{tup}_{j}")
                for q in tup:
                    cnf.append([-a, Z[q][j]])
                cov.append(a)
            cnf.append(cov)
        st, model, dt = run_cadical_timed(cnf, Path(tempfile.gettempdir()) / f"small_{v}_{k}_{t}.cnf", timeout_sec=10)
        if st == "SAT":
            pos = {lit for lit in model if lit > 0}
            blks = [[q for q in range(v) if Z[q][j] in pos] for j in range(L)]
            report[f"pos_{v}_{k}_{t}_L{L}"] = check_known_exact_positive_control(v, k, t, L, blks)
        else:
            print(f"  (small {v},{k},{t} L={L} -> {st})")

    # ALSO verify C(18,11,3) L=9 matches the repo's exact known answer using our covering_prover? We already checked 92 orbits = exact match!
    # Check C(33,25,5) L=10 and C(31,21,4) L=10 with NO symmetry breaking!
    print("\n=== [2] Unsym-broken verification of L=10 UNSAT refutations ===")
    report["no_symbreak"] = check_c33_25_5_raw_no_symbreak()

    print("\n=== [3] Timed L=12/L=13 positive-control probes ===")
    report["L12_L13"] = check_known_L12_constructions()

    (HERE / "positive_control_report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
