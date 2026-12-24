#!/usr/bin/env python3
"""
Fast L=11 probes for C(31, 21, 4) and C(33, 25, 5).

Note:
- For C(31, 21, 4) at L=11: 7 * 31 = 217 < 231 = 21 * 11, so pigeonhole does NOT force degree 6.
  We can test:
    (a) Does the unique (30,20,3,6) link extend to L=11 (using r=6)? (Direct Phi_ext DRAT/SAT.)
    (b) Direct unconstrained SAT over 11 blocks (and/or C++ / Python SA near-covering search)
        to see if an 11-block cover exists (closing exact value = 11!).
- For C(33, 25, 5) at L=11: 8 * 33 = 264 < 275 = 25 * 11, so pigeonhole does NOT force degree 7.
  We test (a) extending the unique (32,24,4,7) link to L=11 via Phi_ext, and
  (b) direct SAT / random-restart search on L=11.
"""

from __future__ import annotations

import itertools
import json
import sys
import time
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from covering_prover import (
    CADICAL_BIN,
    DRAT_TRIM,
    build_phi_ext,
    decode_ext_solution,
    parse_links_file,
    run_cadical_and_drat_trim,
    verify_covering_bruteforce,
)


def probe_extend_link(v: int, k: int, t: int, L: int, r: int, links_path: Path, out_dir: Path, timeout_sec: int = 60):
    out_dir.mkdir(parents=True, exist_ok=True)
    classes = parse_links_file(links_path, r, v - 1, k - 1, t - 1)
    assert len(classes) == 1
    cls = classes[0]
    cnf, X, n_unc, ng = build_phi_ext(v, k, t, L, r, cls, encoder="A", use_sym_break=True)
    cnf_path = out_dir / f"ext_000_L{L}_encA.cnf"
    drat_path = out_dir / f"ext_000_L{L}_encA.drat"
    cnf.to_file(str(cnf_path))
    print(f"[extend ({v},{k},{t}) L={L} r={r}] vars={cnf.nv} clauses={len(cnf.clauses)} uncov={n_unc}")
    t0 = time.time()
    try:
        res = run_cadical_and_drat_trim(cnf_path, drat_path, timeout_sec=timeout_sec)
    except Exception as e:
        return {"status": "TIMEOUT_OR_ERR", "error": str(e), "elapsed": round(time.time() - t0, 3)}
    if res["status"] == "SAT":
        with Cadical195(bootstrap_with=cnf.clauses) as sv:
            assert sv.solve()
            blks = decode_ext_solution(v, r, L, cls, X, sv.get_model())
            ok, uncov = verify_covering_bruteforce(v, k, t, blks)
            res["verified_covering"] = ok
            res["uncovered"] = uncov
            res["blocks"] = blks
            print(f"  -> SAT! verified={ok} uncov={uncov} ({res['solve_time']}s)")
    else:
        print(f"  -> UNSAT verified={res.get('verified')} solve={res['solve_time']}s trim={res.get('trim_time')}s drat={res['drat_bytes']}B")
    return res


def probe_complement_template(v: int, k: int, t: int, L: int, max_zero: int, timeout_sec: int = 30):
    """
    Search for a (v,k,t)-covering with L blocks where every point misses at most `max_zero` blocks
    (i.e. degree >= L - max_zero).
    WAIT: For (31,21,4) with L=11: each block misses 10 points -> total 110 zeros across 31 pts.
    110 / 31 = 3.548 -> average degree 7.45! Degree >= 7 means max_zero = 4; degree >= 6 means max_zero = 5!
    For (33,25,5) with L=11: each block misses 8 points -> total 88 zeros across 33 pts.
    88 / 33 = 2.667 -> average degree 8.33! Degree >= 8 means max_zero = 3; degree >= 7 means max_zero = 4!
    Here we build a direct SAT on Z[q,j] with row degree >= L - max_zero, column weight = k,
    AND lex-ordered columns/rows, bounded by CaDiCaL conflict budget via subprocess!
    """
    # Actually better: use a complement-pattern assumption (e.g. disjoint/regular partition) OR
    # test if degree >= r+1 (which rules out r completely!)
    pool = IDPool()
    cnf = CNF()
    Z = [[pool.id(f"Z_{q}_{j}") for j in range(L)] for q in range(v)]
    for j in range(L):
        cnf.extend(CardEnc.equals([Z[q][j] for q in range(v)], bound=k, vpool=pool, encoding=EncType.seqcounter).clauses)
    r_min = L - max_zero
    for q in range(v):
        cnf.extend(CardEnc.atleast(Z[q], bound=r_min, vpool=pool, encoding=EncType.seqcounter).clauses)
    # Every t-subset covered by >= 1 block
    for tup in itertools.combinations(range(v), t):
        cov = []
        for j in range(L):
            a = pool.id(f"c_{tup}_{j}")
            for q in tup:
                cnf.append([-a, Z[q][j]])
            cov.append(a)
        cnf.append(cov)
    # Lex break rows & cols using simple implication (skip to keep it fast & small)
    out_cnf = HERE / f"probe_{v}_{k}_{t}_L{L}_d{r_min}.cnf"
    out_drat = HERE / f"probe_{v}_{k}_{t}_L{L}_d{r_min}.drat"
    cnf.to_file(str(out_cnf))
    print(f"[direct ({v},{k},{t}) L={L} min_deg={r_min}] vars={cnf.nv} clauses={len(cnf.clauses)}")
    t0 = time.time()
    import subprocess
    proc = subprocess.run([CADICAL_BIN, "--binary", str(out_cnf), str(out_drat)], capture_output=True, text=True, timeout=timeout_sec)
    dt = round(time.time() - t0, 3)
    if proc.returncode == 10:
        # Extract model
        model = []
        for line in proc.stdout.splitlines():
            if line.startswith("v "):
                model.extend(int(x) for x in line[2:].split() if x != "0")
        pos = {lit for lit in model if lit > 0}
        blks = [[q for q in range(v) if Z[q][j] in pos] for j in range(L)]
        ok, uncov = verify_covering_bruteforce(v, k, t, blks)
        print(f"  -> SAT! verified={ok} uncov={uncov} ({dt}s)")
        return {"status": "SAT", "verified_covering": ok, "uncovered": uncov, "blocks": blks, "time": dt}
    elif proc.returncode == 20:
        # Verify with drat-trim!
        tproc = subprocess.run([DRAT_TRIM, str(out_cnf), str(out_drat)], capture_output=True, text=True, timeout=180)
        ver = ("s VERIFIED" in tproc.stdout) and (tproc.returncode == 0)
        print(f"  -> UNSAT! drat_verified={ver} ({dt}s)")
        return {"status": "UNSAT", "verified": ver, "time": dt, "cnf": str(out_cnf), "drat": str(out_drat)}
    return {"status": f"EXIT_{proc.returncode}", "time": dt}


def main():
    results = {}
    print("=== Probe 1: C(31,21,4) L=11 extending unique (30,20,3,6) link ===")
    results["c31_21_4_L11_ext_r6"] = probe_extend_link(
        31, 21, 4, 11, 6, HERE / "links_30_20_3_6.txt", HERE / "c31_21_4_L11", timeout_sec=60
    )
    print("=== Probe 2: C(33,25,5) L=11 extending unique (32,24,4,7) link ===")
    results["c33_25_5_L11_ext_r7"] = probe_extend_link(
        33, 25, 5, 11, 7, HERE / "links_32_24_4_7.txt", HERE / "c33_25_5_L11", timeout_sec=60
    )
    # Also note: if C(31,21,4) L=11 has NO point of degree 6 (i.e. min_deg >= 7),
    # then every point misses <= 4 blocks! Check if min_deg=7 works or is UNSAT!
    if results["c31_21_4_L11_ext_r6"]["status"] == "UNSAT":
        print("=== Probe 1b: C(31,21,4) L=11 min_deg >= 7 (30s cap) ===")
        try:
            results["c31_21_4_L11_d7"] = probe_complement_template(31, 21, 4, 11, max_zero=4, timeout_sec=30)
        except Exception as e:
            results["c31_21_4_L11_d7"] = {"status": "TIMEOUT", "error": str(e)}
            print(f"  -> TIMEOUT: {e}")

    (HERE / "probe_L11_results.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
