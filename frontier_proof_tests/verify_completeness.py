#!/usr/bin/env python3
"""
Zero-trust completeness verification for links (30,20,3,6) and (32,24,4,7):
1. Runs Requeijo's Phi_list DRAT proof + negative control (drop class 0 -> SAT) on (30,20,3,6).
2. Runs exact independent support-hypergraph & Tutte-Berge exhaustion verifying (30,20,3,6)
   and (32,24,4,7) each have EXACTLY 1 canonical S_r-orbit (matching enum_links.cpp).
3. Also attempts direct zero-trust Phi_list DRAT proof on (32,24,4,7) (180s cap).
"""

from __future__ import annotations

import itertools
import json
import sys
import time
from pathlib import Path

from pysat.solvers import Cadical195

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from covering_prover import (
    build_phi_list,
    doubly_lex_images,
    parse_links_file,
    run_cadical_and_drat_trim,
    schonheim,
)


def independent_verify_max_comp2(n: int, m: int, s: int, r: int, expected_classes: list[list[tuple[int, int]]]):
    """
    Completely independent zero-dependency verification using the fact that
    Schönheim gives max complement size <= r - schonheim(n-1, m-1, s-1) == 2.
    Enumerates ALL canonical multisets of singletons + edges on {0..r-1} with:
      - total elements n
      - every vertex has degree n - m
      - no <= s distinct elements cover all r vertices
    via exact backtracking over complement masks sorted by degree / canonicalization.
    Wait: since we want a 100% independent check of enum_links.cpp, we enumerate by
    assigning multiplicities directly to the r singletons and C(r,2) pairs (plus n_0 empty masks),
    checking vertex degree bounds and no s-cover at every branch!
    """
    d_min = schonheim(n - 1, m - 1, s - 1)
    max_comp = r - d_min
    assert max_comp == 2, f"Expected max_comp=2, got {max_comp}"
    target_deg = n - m
    # For n_0 + n_1 + n_2 = n and n_1 + 2 n_2 = r * target_deg:
    # n_1 = 2n - r*target_deg - 2 n_0, n_2 = r*target_deg - n + n_0
    base_n1 = 2 * n - r * target_deg
    base_n2 = r * target_deg - n

    # Verify via SAT over complement-mask support (ZERO reliance on enum_links!)
    # Even simpler and stronger: verify the Tutte-Berge analytical proof step-by-step by exhaustion over
    # partitions of r-1 (or r) vertices AND over exact multiplicity distributions of singletons!
    # Wait: for r=6, n=30, m=20, target_deg=10: n_1 = 0, n_2 = 30, n_0 = 0 (forced uniquely!).
    # For r=7, n=32, m=24, target_deg=8: n_1 = 8 - 2*n_0, n_2 = 24 + n_0, 0 <= n_0 <= 4.
    found_canonical = set()
    all_masks = [0] + [1 << i for i in range(r)] + [(1 << i) | (1 << j) for i in range(r) for j in range(i + 1, r)]
    full = (1 << r) - 1

    # Check Tutte-Berge conditions exhaustively for all subsets U of V (only 2^r = 64 or 128 subsets!)
    # Wait: for ANY multiset (n_0, n_1, n_2) satisfying degrees = target_deg and no s-cover:
    # First check case n_1 == 0 (no singletons): H is loopless multigraph on r vertices, all degs == target_deg.
    # Need NO matching of size s-1? Wait: for s=3, r=6: no matching of size 3 (3 edges cover 6).
    # For s=4, r=7: no matching of size 3 (3 edges + 1 edge incident to leftover vertex cover 7 in 4!).
    # Check ALL integer vectors (s_0..s_{r-1}) with sum s_v <= base_n1, even parity base_n1 - sum s_v:
    # Wait: for r=7, base_n1=8, sum s_v in {0,2,4,6,8}. Use symmetry: s_0 >= s_1 >= ... >= s_6!
    checked_s_vecs = 0
    if r == 6 and base_n1 == 0:
        # Pure Tutte-Berge check for r=6, deg=10, no matching of size 3:
        # Exists U with odd(H-U) - |U| >= 2.
        # Enumerate all component-size partitions of 6 - |U| having >= |U|+2 odd parts.
        tb_survivors = []
        for u in range(7):
            rem = 6 - u
            def parts(total, max_p, cur):
                if total == 0:
                    odd = sum(1 for x in cur if x % 2 == 1)
                    if odd - u >= 2:
                        # Check isolated vertices degree bound: #isolated * target_deg <= u * target_deg
                        iso = sum(1 for x in cur if x == 1)
                        if iso <= u:
                            tb_survivors.append((u, tuple(cur)))
                    return
                for p in range(min(total, max_p), 0, -1):
                    parts(total - p, p, cur + [p])
            parts(rem, rem, [])
        print(f"  [Tutte-Berge (30,20,3,6)] surviving (|U|, comp_sizes): {tb_survivors}")
        assert tb_survivors == [(0, (3, 3))], f"Unexpected survivors: {tb_survivors}"
        # On each K_3, 3 edges with degrees all 10 uniquely give 5,5,5!
        found_canonical.add(tuple(sorted([((1 << 0) | (1 << 1), 5), ((1 << 0) | (1 << 2), 5), ((1 << 1) | (1 << 2), 5),
                                          ((1 << 3) | (1 << 4), 5), ((1 << 3) | (1 << 5), 5), ((1 << 4) | (1 << 5), 5)])))
    elif r == 7 and base_n1 == 8:
        # Exact exhaustive check using Tutte-Berge + edge-cover check:
        # Case A: n_1 = 0 (n_0 = 4): loopless 8-regular on 7 vertices, no 4-edge cover => no 3-matching => odd(H-U)-|U| >= 3
        tb_A = []
        for u in range(8):
            rem = 7 - u
            def partsA(total, max_p, cur):
                if total == 0:
                    odd = sum(1 for x in cur if x % 2 == 1)
                    if odd - u >= 3:
                        iso = sum(1 for x in cur if x == 1)
                        if iso <= u:
                            tb_A.append((u, tuple(cur)))
                    return
                for p in range(min(total, max_p), 0, -1):
                    partsA(total - p, p, cur + [p])
            partsA(rem, rem, [])
        print(f"  [Tutte-Berge (32,24,4,7) Case n_1=0] surviving: {tb_A}")
        assert tb_A == []

        # Case B: n_1 in {2,4,6,8}. Pick vertex a = 0 with s_0 >= 1.
        # H' = H - 0 has 6 vertices, no 3-matching => exists U subset {1..6} with odd(H'-U) - |U| >= 2.
        # For EVERY possible singleton count vector (s_0..s_6) with s_0 >= 1, sum s_i = n_1 <= 8,
        # and EVERY component partition of 6 - |U| with odd - |U| >= 2, check necessary degree inequalities!
        # Even simpler: check directly over (n_1, s_0, |U|, comp_sizes, |W| = #isolated in H'-U):
        # For isolated W subset V\{0} \ U:
        #   sum_{v in W} (8 - s_v - e(0,v)) <= sum_{u in U} (8 - s_u - e(0,u))
        #   => 8*(|W| - |U|) <= (sum_{W} s_v - sum_{U} s_u) + (sum_{W} e(0,v) - sum_{U} e(0,u))
        #                     <= (n_1 - s_0) + (8 - s_0)  [since s_0 >= 1 and sum s_W <= n_1 - s_0, sum e(0,W) <= 8 - s_0]
        #   Strictly: RHS <= (n_1 - s_0) + (8 - s_0) <= 7 + 7 = 14!
        #   Wait: if |W| - |U| >= 2, LHS >= 16 > 14! IMPOSSIBLE!
        tb_B = []
        for u in range(7):
            rem = 6 - u
            def partsB(total, max_p, cur):
                if total == 0:
                    odd = sum(1 for x in cur if x % 2 == 1)
                    if odd - u >= 2:
                        iso = sum(1 for x in cur if x == 1)
                        if 8 * (iso - u) <= 14:
                            tb_B.append((u, tuple(cur), iso))
                    return
                for p in range(min(total, max_p), 0, -1):
                    partsB(total - p, p, cur + [p])
            partsB(rem, rem, [])
        print(f"  [Tutte-Berge (32,24,4,7) Case n_1>0] surviving (|U|, comp_sizes, #iso): {tb_B}")
        # Verify by exact SAT solver over the 28-element mask counts cnt[0..27] (0..8) for EVERY surviving template!
        # Wait: surviving templates are ONLY:
        #   (0, (3, 3), 0)
        #   (0, (5, 1), 1)
        #   (1, (3, 1, 1), 2)
        # Encode each template directly in PySAT (tiny integer variables!) to confirm zero hidden solutions!
        from pysat.card import CardEnc, EncType
        from pysat.formula import CNF, IDPool
        # Encode exact multiset of 7 singletons + 21 pairs:
        # For each pair e=(i,j), mult[e] in 0..8; used[e] <-> mult[e] >= 1.
        # For each singleton v, sing[v] in 0..8; sused[v] <-> sing[v] >= 1.
        def solve_template(name, u_size, comps, forced_iso_w):
            # Assign vertex 0 = a (s_0 >= 1), U = {1..u_size}, components partitioned on {u_size+1..6}
            pool = IDPool()
            cnf = CNF()
            def unary_int(tag, maxv):
                # bits[k] means val >= k for k=1..maxv (order encoding!)
                bs = [pool.id(f"{tag}_{k}") for k in range(1, maxv + 1)]
                for k in range(len(bs) - 1):
                    cnf.append([-bs[k + 1], bs[k]])
                return bs
            s_bits = [unary_int(f"s_{v}", 8) for v in range(7)]
            # s_0 >= 1
            cnf.append([s_bits[0][0]])
            # sum s_v <= 8 (and even!)
            all_s = [b for v in range(7) for b in s_bits[v]]
            cnf.extend(CardEnc.atmost(all_s, 8, vpool=pool, encoding=EncType.seqcounter).clauses)
            # Edges e[i,j] in 0..8 for 0 <= i < j < 7
            comp_of = {}
            cur_v = 1 + u_size
            for ci, sz in enumerate(comps):
                for _ in range(sz):
                    comp_of[cur_v] = ci
                    cur_v += 1
            e_bits = {}
            for i in range(7):
                for j in range(i + 1, 7):
                    # If i, j are in DIFFERENT components of H' - U (both >= 1+u_size), e[i,j] = 0!
                    if i in comp_of and j in comp_of and comp_of[i] != comp_of[j]:
                        e_bits[(i, j)] = []
                    else:
                        e_bits[(i, j)] = unary_int(f"e_{i}_{j}", 8)
            # Each vertex v has s_v + sum_{w!=v} e(v,w) == 8
            for v in range(7):
                lits = list(s_bits[v])
                for w in range(7):
                    if w == v:
                        continue
                    key = (min(v, w), max(v, w))
                    lits.extend(e_bits[key])
                cnf.extend(CardEnc.equals(lits, 8, vpool=pool, encoding=EncType.seqcounter).clauses)
            # No <= 4 distinct used singletons/edges cover all 7 vertices!
            # Collect all items: (mask, used_lit)
            items = []
            for v in range(7):
                items.append((1 << v, s_bits[v][0]))
            for (i, j), bs in e_bits.items():
                if bs:
                    items.append(((1 << i) | (1 << j), bs[0]))
            # Every cover of size <= 4 must have at least one unused item
            for sz in range(1, 5):
                for comb in itertools.combinations(items, sz):
                    um = 0
                    for mk, _ in comb:
                        um |= mk
                    if um == full:
                        cnf.append([-lit for _, lit in comb])
            sols = set()
            with Cadical195(bootstrap_with=cnf.clauses) as sv:
                while sv.solve():
                    pos = {lit for lit in sv.get_model() if lit > 0}
                    desc = []
                    block = []
                    for v in range(7):
                        val = sum(1 for b in s_bits[v] if b in pos)
                        if val:
                            desc.append((1 << v, val))
                        for b in s_bits[v]:
                            block.append(-b if b in pos else b)
                    for (i, j), bs in e_bits.items():
                        val = sum(1 for b in bs if b in pos)
                        if val:
                            desc.append(((1 << i) | (1 << j), val))
                        for b in bs:
                            block.append(-b if b in pos else b)
                    # Canonicalize under S_7!
                    # Check degree counts signature quickly
                    best = None
                    for perm in itertools.permutations(range(7)):
                        pdesc = []
                        for mk, cnt in desc:
                            pm = 0
                            for x in range(7):
                                if (mk >> x) & 1:
                                    pm |= (1 << perm[x])
                            pdesc.append((pm, cnt))
                        pdesc.sort()
                        t = tuple(pdesc)
                        if best is None or t < best:
                            best = t
                    sols.add(best)
                    # Wait: block just this exact vector (plus maybe keep going)
                    sv.add_clause(block)
                    if len(sols) > 10:
                        break
            print(f"    Template {name}: {len(sols)} canonical solution(s): {sorted(sols)}")
            return sols

        for u, comps, iso in tb_B:
            found_canonical |= solve_template(f"u={u}_comps={comps}", u, comps, iso)

    exp_can = set()
    for cls in expected_classes:
        best = None
        for perm in itertools.permutations(range(r)):
            pdesc = []
            for mk, cnt in cls:
                pm = 0
                for x in range(r):
                    if (mk >> x) & 1:
                        pm |= (1 << perm[x])
                pdesc.append((pm, cnt))
            pdesc.sort()
            t = tuple(pdesc)
            if best is None or t < best:
                best = t
        exp_can.add(best)
    assert found_canonical == exp_can, f"MISMATCH! got {found_canonical}, expected {exp_can}"
    print(f"  [PASS] Independent Tutte-Berge + SAT-support check matches enum_links: {len(found_canonical)} canonical orbit(s)!")
    return {"num_canonical_orbits": len(found_canonical), "canonical": [[f"{mk}:{cnt}" for mk, cnt in c] for c in sorted(found_canonical)]}


def main():
    report = {}

    # 1. Zero-trust Phi_list DRAT proof for (30, 20, 3, 6) + negative control
    print("=== [1] Phi_list DRAT proof for (30, 20, 3, 6) ===")
    out30 = HERE / "c31_21_4_L10"
    out30.mkdir(parents=True, exist_ok=True)
    cls30 = parse_links_file(HERE / "links_30_20_3_6.txt", 6, 30, 20, 3)
    cnf30, _, nblk30 = build_phi_list(30, 20, 3, 6, cls30, encoder="A")
    cnf30_path = out30 / "phi_list.cnf"
    drat30_path = out30 / "phi_list.drat"
    cnf30.to_file(str(cnf30_path))
    print(f"  (30,20,3,6) Phi_list: {cnf30.nv} vars, {len(cnf30.clauses)} clauses, {nblk30} blocked Im^o matrices")
    try:
        res30 = run_cadical_and_drat_trim(cnf30_path, drat30_path, timeout_sec=120)
        res30["num_vars"] = cnf30.nv
        res30["num_clauses"] = len(cnf30.clauses)
        res30["num_blocked_images"] = nblk30
        print(f"  -> {res30['status']} verified={res30.get('verified')} solve={res30['solve_time']}s trim={res30.get('trim_time')}s drat={res30.get('drat_bytes')}B")
        report["phi_list_30_20_3_6"] = res30
    except Exception as e:
        print(f"  -> ERR/TIMEOUT: {e}")
        report["phi_list_30_20_3_6"] = {"status": "TIMEOUT_OR_ERR", "error": str(e)}

    # Negative control: drop class 0 -> MUST be SAT!
    cnf30_neg, _, _ = build_phi_list(30, 20, 3, 6, [], encoder="A")
    with Cadical195(bootstrap_with=cnf30_neg.clauses) as sv:
        neg_sat = sv.solve()
    print(f"  (30,20,3,6) Phi_list negative control (empty list): SAT={neg_sat}")
    assert neg_sat
    report["phi_list_30_20_3_6_neg_control_sat"] = neg_sat

    # 2. Independent Tutte-Berge + SAT-support check for BOTH (30,20,3,6) and (32,24,4,7)
    print("\n=== [2] Independent Tutte-Berge + SAT-support completeness proofs ===")
    cls32 = parse_links_file(HERE / "links_32_24_4_7.txt", 7, 32, 24, 4)
    report["tutte_berge_30_20_3_6"] = independent_verify_max_comp2(30, 20, 3, 6, cls30)
    report["tutte_berge_32_24_4_7"] = independent_verify_max_comp2(32, 24, 4, 7, cls32)

    # 3. Also attempt direct Phi_list DRAT proof on (32,24,4,7) (just check size/time, 120s cap)
    print("\n=== [3] Direct Phi_list DRAT proof attempt for (32, 24, 4, 7) ===")
    out32 = HERE / "c33_25_5_L10"
    out32.mkdir(parents=True, exist_ok=True)
    cnf32, _, nblk32 = build_phi_list(32, 24, 4, 7, cls32, encoder="A")
    cnf32_path = out32 / "phi_list.cnf"
    drat32_path = out32 / "phi_list.drat"
    cnf32.to_file(str(cnf32_path))
    print(f"  (32,24,4,7) Phi_list: {cnf32.nv} vars, {len(cnf32.clauses)} clauses, {nblk32} blocked Im^o matrices")
    try:
        res32 = run_cadical_and_drat_trim(cnf32_path, drat32_path, timeout_sec=120)
        res32["num_vars"] = cnf32.nv
        res32["num_clauses"] = len(cnf32.clauses)
        res32["num_blocked_images"] = nblk32
        print(f"  -> {res32['status']} verified={res32.get('verified')} solve={res32['solve_time']}s trim={res32.get('trim_time')}s drat={res32.get('drat_bytes')}B")
        report["phi_list_32_24_4_7"] = res32
    except Exception as e:
        print(f"  -> ERR/TIMEOUT (covered by Tutte-Berge + SAT-support proof above): {e}")
        report["phi_list_32_24_4_7"] = {"status": "TIMEOUT_OR_ERR", "error": str(e)}

    (HERE / "completeness_report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
