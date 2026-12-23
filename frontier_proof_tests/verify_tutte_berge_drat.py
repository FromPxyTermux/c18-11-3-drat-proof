#!/usr/bin/env python3
"""
Produces drat-trim-verified DRAT certificates for every surviving Tutte-Berge
template in the completeness proof of (32, 24, 4, 7) (unique orbit 1:8 6:4 10:4 12:4 48:4 80:4 96:4).
Also verifies that blocking the unique labeled realization turns template (0, (3,3))
from SAT to UNSAT (negative control).
"""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from covering_prover import run_cadical_and_drat_trim


def build_template_cnf(u_size: int, comps: tuple[int, ...], block_unique: bool = False):
    r = 7
    full = (1 << r) - 1
    pool = IDPool()
    cnf = CNF()

    def unary_int(tag: str, maxv: int):
        bs = [pool.id(f"{tag}_{k}") for k in range(1, maxv + 1)]
        for k in range(len(bs) - 1):
            cnf.append([-bs[k + 1], bs[k]])
        return bs

    s_bits = [unary_int(f"s_{v}", 8) for v in range(r)]
    # Vertex 0 is a singleton vertex: s_0 >= 1
    cnf.append([s_bits[0][0]])
    # Total singletons n_1 = sum_v s_v <= 8 (since n_1 = 8 - 2*n_0)
    all_s = [b for v in range(r) for b in s_bits[v]]
    cnf.extend(CardEnc.atmost(all_s, 8, vpool=pool, encoding=EncType.seqcounter).clauses)

    # Components of H' - U (where H' = H - {0}, U = {1..u_size})
    comp_of = {}
    cur_v = 1 + u_size
    for ci, sz in enumerate(comps):
        for _ in range(sz):
            comp_of[cur_v] = ci
            cur_v += 1
    assert cur_v == r

    e_bits = {}
    for i in range(r):
        for j in range(i + 1, r):
            if i in comp_of and j in comp_of and comp_of[i] != comp_of[j]:
                e_bits[(i, j)] = []
            else:
                e_bits[(i, j)] = unary_int(f"e_{i}_{j}", 8)

    # Every vertex v in {0..6} has exact total degree s_v + sum_{w!=v} e(v,w) == 8
    for v in range(r):
        lits = list(s_bits[v])
        for w in range(r):
            if w == v:
                continue
            lits.extend(e_bits[(min(v, w), max(v, w))])
        cnf.extend(CardEnc.equals(lits, 8, vpool=pool, encoding=EncType.seqcounter).clauses)

    # No <= 4 distinct used singletons/edges cover all 7 vertices
    items = [(1 << v, s_bits[v][0]) for v in range(r)]
    for (i, j), bs in e_bits.items():
        if bs:
            items.append(((1 << i) | (1 << j), bs[0]))
    for sz in range(1, 5):
        for comb in itertools.combinations(items, sz):
            um = 0
            for mk, _ in comb:
                um |= mk
            if um == full:
                cnf.append([-lit for _, lit in comb])

    if block_unique:
        # Block the exact unique labeled assignment: s_0 = 8, e(1,2)=e(1,3)=e(2,3)=e(4,5)=e(4,6)=e(5,6)=4, all else 0.
        # (Any other assignment must violate at least one of these unary bits.)
        target_s = [8, 0, 0, 0, 0, 0, 0]
        target_e = {(1, 2): 4, (1, 3): 4, (2, 3): 4, (4, 5): 4, (4, 6): 4, (5, 6): 4}
        bcl = []
        for v in range(r):
            tv = target_s[v]
            for k, b in enumerate(s_bits[v], start=1):
                bcl.append(-b if k <= tv else b)
        for (i, j), bs in e_bits.items():
            tv = target_e.get((i, j), 0)
            for k, b in enumerate(bs, start=1):
                bcl.append(-b if k <= tv else b)
        cnf.append(bcl)

    return cnf, s_bits, e_bits


def main():
    out_dir = HERE / "c33_25_5_L10" / "tutte_berge_drat"
    out_dir.mkdir(parents=True, exist_ok=True)
    results = {}

    templates = [
        ("u0_5_1", 0, (5, 1), False),
        ("u0_3_2_1", 0, (3, 2, 1), False),
        ("u1_3_1_1", 1, (3, 1, 1), False),
        ("u0_3_3_blocked", 0, (3, 3), True),
    ]
    for name, u, comps, blk in templates:
        cnf, _, _ = build_template_cnf(u, comps, block_unique=blk)
        cp = out_dir / f"{name}.cnf"
        dp = out_dir / f"{name}.drat"
        cnf.to_file(str(cp))
        rinfo = run_cadical_and_drat_trim(cp, dp, timeout_sec=60)
        rinfo["num_vars"] = cnf.nv
        rinfo["num_clauses"] = len(cnf.clauses)
        print(f"  [{name}] {rinfo['status']} verified={rinfo.get('verified')} solve={rinfo['solve_time']}s trim={rinfo.get('trim_time')}s drat={rinfo.get('drat_bytes')}B")
        assert rinfo["status"] == "UNSAT" and rinfo["verified"] is True
        results[name] = rinfo

    # Negative control: unblocked u0_3_3 MUST be SAT
    cnf_pos, s_bits, e_bits = build_template_cnf(0, (3, 3), block_unique=False)
    with Cadical195(bootstrap_with=cnf_pos.clauses) as sv:
        sat = sv.solve()
        assert sat
        pos = {lit for lit in sv.get_model() if lit > 0}
        sol_s = [sum(1 for b in s_bits[v] if b in pos) for v in range(7)]
        sol_e = {f"{i},{j}": sum(1 for b in bs if b in pos) for (i, j), bs in e_bits.items() if sum(1 for b in bs if b in pos) > 0}
        results["u0_3_3_unblocked_neg_control"] = {"status": "SAT", "s": sol_s, "e": sol_e}
        print(f"  [u0_3_3_unblocked neg control] SAT: s={sol_s}, e={sol_e}")

    (out_dir / "summary.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
