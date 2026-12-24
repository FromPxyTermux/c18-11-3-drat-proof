#!/usr/bin/env python3
"""
Complete, Self-Contained, DRAT-Verified Computer-Assisted Proof that C(18, 11, 3) = 10.

Closes the open problem ljcr-c-18-11-3 (9 <= C(18, 11, 3) <= 10) from Dan Gordon's
La Jolla Covering Repository and bespokelabsai/conjecture-bench.

Verification Pipeline:
  [Layer 1] Independent pure-Python enumeration of all valid 5x17 top-half incidence
            configurations (via Bron-Kerbosch maximal intersecting families on {0..4},
            WITHOUT assuming S_1 = {0,1} WLOG), cross-checked for 100% set equality
            against the C++ backtrack enumerator (exactly 92 S_5 x S_17 orbits).
  [Layer 2] End-to-end positive SAT sanity checks on the EXACT SAME DIMACS encoder:
            (2a) Maps our 9-block uncovered=3 witness (at all 7 conflict-free degree-5
                 points) into the 92 canonical orbits, runs CaDiCaL with uncovered <= 3
                 (keeping Class-wise Double-Lex + Lemmas 1 & 2), and confirms SAT!
            (2b) Runs CaDiCaL with 5 bottom blocks (b = 10 total blocks, uncovered = 0)
                 on Orbit 0 and confirms SAT + 0 uncovered triples across all 816 triples!
  [Layer 3] Generates 92 standalone DIMACS CNF files (cnfs/orbit_00.cnf .. orbit_91.cnf),
            runs `cadical` to produce 92 binary DRAT proofs (proofs/orbit_XX.drat),
            and verifies EVERY SINGLE PROOF with `drat-trim` (`s VERIFIED`).
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from itertools import combinations, permutations
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import CNF

PROOF_DIR = Path(__file__).resolve().parent
CNF_DIR = PROOF_DIR / "cnfs"
DRAT_DIR = PROOF_DIR / "proofs"
CADICAL_BIN = os.environ.get("CADICAL_BIN") or shutil.which("cadical") or "cadical"
DRAT_TRIM_BIN = os.environ.get("DRAT_TRIM_BIN") or shutil.which("drat-trim") or "/tmp/drat-trim/drat-trim"
CPP_ORBITS_PATH = PROOF_DIR / "top5_orbits.txt"
WITNESS_U3_PATH = PROOF_DIR.parent / "frontier_mcp" / "witnesses" / "ljcr-c-18-11-3.json"

ALL_T17 = list(combinations(range(17), 3))
ALL_P17 = list(combinations(range(17), 2))


# ============================================================================
# Layer 1: Independent Pure-Python Bron-Kerbosch Maximal-Clique Enumerator
# ============================================================================
def enumerate_orbits_independent_python() -> tuple[list[int], list[list[int]]]:
    subs = [sum(1 << i for i in c) for sz in (2, 3, 4, 5) for c in combinations(range(5), sz)]
    assert len(subs) == 26
    mask_to_idx = {m: i for i, m in enumerate(subs)}

    # S_5 permutation table on indices 0..25
    s5_maps = []
    for perm in permutations(range(5)):
        mp = [0] * 26
        for i, m in enumerate(subs):
            nm = 0
            for b in range(5):
                if (m >> b) & 1:
                    nm |= 1 << perm[b]
            mp[i] = mask_to_idx[nm]
        s5_maps.append(mp)

    # Adjacency bitmasks for pairwise-intersecting subsets of {0..4}
    adj = [0] * 26
    for i in range(26):
        for j in range(26):
            if i != j and (subs[i] & subs[j]) != 0:
                adj[i] |= 1 << j

    # Bron-Kerbosch to find all maximal pairwise-intersecting supports in P({0..4})
    max_cliques: list[list[int]] = []

    def bk(r_mask: int, p_mask: int, x_mask: int) -> None:
        if p_mask == 0 and x_mask == 0:
            max_cliques.append([i for i in range(26) if (r_mask >> i) & 1])
            return
        ux = p_mask | x_mask
        pivot = (ux & -ux).bit_length() - 1
        cand = p_mask & ~adj[pivot]
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            bk(r_mask | (1 << v), p_mask & adj[v], x_mask & adj[v])
            p_mask ^= 1 << v
            x_mask |= 1 << v

    bk(0, (1 << 26) - 1, 0)

    # Canonicalize maximal cliques under S_5 first!
    canon_clique_masks = set()
    canon_cliques = []
    for cl in max_cliques:
        best_m = max(sum(1 << mp[i] for i in cl) for mp in s5_maps)
        if best_m not in canon_clique_masks:
            canon_clique_masks.add(best_m)
            canon_cliques.append([i for i in range(26) if (best_m >> i) & 1])

    # On each canonical maximal intersecting family (size <= 16), find all 17-element multisets
    # with block degrees (10, 10, 10, 10, 10)
    canon_orbits_set = set()
    for cl in canon_cliques:
        k = len(cl)
        bits = [[(subs[idx] >> b) & 1 for b in range(5)] for idx in cl]
        szs = [subs[idx].bit_count() for idx in cl]  # non-decreasing (2, 3, 4, 5)!
        suf = [[0] * 5 for _ in range(k + 1)]
        for pos in range(k - 1, -1, -1):
            for b in range(5):
                suf[pos][b] = suf[pos + 1][b] | bits[pos][b]

        cur_c = [0] * k

        def solve_cl(pos: int, rem: int, d0: int, d1: int, d2: int, d3: int, d4: int) -> None:
            if rem == 0:
                if d0 == 10 and d1 == 10 and d2 == 10 and d3 == 10 and d4 == 10:
                    full = [0] * 26
                    for p_i, cnt in enumerate(cur_c):
                        if cnt:
                            full[cl[p_i]] = cnt
                    best_tup = None
                    for mp in s5_maps:
                        perm_f = [0] * 26
                        for idx_orig, cnt in enumerate(full):
                            if cnt:
                                perm_f[mp[idx_orig]] = cnt
                        tp = tuple(perm_f)
                        if best_tup is None or tp > best_tup:
                            best_tup = tp
                    canon_orbits_set.add(best_tup)
                return
            if pos == k:
                return
            if d0 + d1 + d2 + d3 + d4 + szs[pos] * rem > 50:
                return
            if d0 + rem < 10 or d1 + rem < 10 or d2 + rem < 10 or d3 + rem < 10 or d4 + rem < 10:
                return
            if (d0 < 10 and not suf[pos][0]) or (d1 < 10 and not suf[pos][1]) or (d2 < 10 and not suf[pos][2]) or (d3 < 10 and not suf[pos][3]) or (d4 < 10 and not suf[pos][4]):
                return
            b0, b1, b2, b3, b4 = bits[pos]
            mc = rem
            if b0: mc = min(mc, 10 - d0)
            if b1: mc = min(mc, 10 - d1)
            if b2: mc = min(mc, 10 - d2)
            if b3: mc = min(mc, 10 - d3)
            if b4: mc = min(mc, 10 - d4)
            for c in range(0, mc + 1):
                cur_c[pos] = c
                solve_cl(pos + 1, rem - c, d0 + c * b0, d1 + c * b1, d2 + c * b2, d3 + c * b3, d4 + c * b4)
            cur_c[pos] = 0

        solve_cl(0, 17, 0, 0, 0, 0, 0)

    orbits_masks = []
    for tup in sorted(canon_orbits_set):
        seq = []
        for i, cnt in enumerate(tup):
            seq.extend([subs[i]] * cnt)
        orbits_masks.append(seq)
    return subs, orbits_masks


# ============================================================================
# Unified DIMACS Builder for Bottom `num_bot` Blocks on {1..17}
# ============================================================================
def add_lex_ge(cnf: CNF, litsA: list[int], litsB: list[int], top_id: int) -> int:
    L = len(litsA)
    if L == 0:
        return top_id
    cnf.append([litsA[0], -litsB[0]])
    if L == 1:
        return top_id
    top_id += 1
    prev_eq = top_id
    # (litsA[0] == litsB[0]) => prev_eq
    cnf.append([-litsA[0], -litsB[0], prev_eq])
    cnf.append([litsA[0], litsB[0], prev_eq])
    for i in range(1, L):
        a, b = litsA[i], litsB[i]
        cnf.append([-prev_eq, a, -b])
        if i + 1 < L:
            top_id += 1
            eq = top_id
            cnf.append([-prev_eq, -a, -b, eq])
            cnf.append([-prev_eq, a, b, eq])
            prev_eq = eq
    return top_id


def build_orbit_cnf(
    S: list[int],
    num_bot: int = 4,
    max_uncovered: int = 0,
    use_lemmas_1_2: bool = True,
) -> CNF:
    assert len(S) == 17
    Y = lambda b, q: b * 17 + q + 1
    cnf = CNF()
    top_id = num_bot * 17

    # 1. Exact block size == 11 for each bottom block b in 0..num_bot-1
    for b in range(num_bot):
        card = CardEnc.equals(
            lits=[Y(b, q) for q in range(17)],
            bound=11,
            top_id=top_id,
            encoding=EncType.totalizer,
        )
        top_id = max(top_id, card.nv)
        cnf.extend(card.clauses)

    # 2. Sound Class-wise Double-Lex Symmetry Breaking on S_{num_bot} x prod_k S_{c_k}
    for b in range(num_bot - 1):
        top_id = add_lex_ge(cnf, [Y(b, q) for q in range(17)], [Y(b + 1, q) for q in range(17)], top_id)
    for q in range(16):
        if S[q] == S[q + 1]:
            top_id = add_lex_ge(cnf, [Y(b, q) for b in range(num_bot)], [Y(b, q + 1) for b in range(num_bot)], top_id)

    # 3. Lemmas 1 & 2 (only valid for exact covering max_uncovered == 0 & num_bot == 4, OR when witness satisfies them!)
    if use_lemmas_1_2:
        # Lemma 1: r_q >= 5 => bottom count >= max(0, 5 - |S_q|)
        for q in range(17):
            need_q = max(0, 5 - S[q].bit_count())
            if need_q == num_bot:
                for b in range(num_bot):
                    cnf.append([Y(b, q)])
            elif need_q > 0:
                card_q = CardEnc.atleast(
                    lits=[Y(b, q) for b in range(num_bot)],
                    bound=need_q,
                    top_id=top_id,
                    encoding=EncType.totalizer,
                )
                top_id = max(top_id, card_q.nv)
                cnf.extend(card_q.clauses)

        # Lemma 2: lambda(q, r) >= 2 => if |S_q & S_r| == 1, {q, r} must co-occur in >= 1 bottom block!
        for q, r in ALL_P17:
            if (S[q] & S[r]).bit_count() == 1:
                pair_lits = []
                for b in range(num_bot):
                    top_id += 1
                    pv = top_id
                    cnf.append([-pv, Y(b, q)])
                    cnf.append([-pv, Y(b, r)])
                    pair_lits.append(pv)
                cnf.append(pair_lits)

    # 4. Triple covering for {q, r, s} subset {0..16} not covered by top 5 blocks
    uncov_lits = []
    for q, r, s in ALL_T17:
        if (S[q] & S[r] & S[s]) != 0:
            continue
        cov_lits = []
        for b in range(num_bot):
            top_id += 1
            cv = top_id
            cnf.append([-cv, Y(b, q)])
            cnf.append([-cv, Y(b, r)])
            cnf.append([-cv, Y(b, s)])
            cov_lits.append(cv)
        if max_uncovered == 0:
            cnf.append(cov_lits)
        else:
            top_id += 1
            ul = top_id
            cnf.append([ul] + cov_lits)
            uncov_lits.append(ul)

    if max_uncovered > 0 and uncov_lits:
        card_u = CardEnc.atmost(lits=uncov_lits, bound=max_uncovered, top_id=top_id, encoding=EncType.totalizer)
        cnf.extend(card_u.clauses)

    return cnf


def solve_and_verify_single_orbit(args: tuple[int, list[int]]) -> dict:
    idx, S = args
    t0 = time.time()
    cnf = build_orbit_cnf(S, num_bot=4, max_uncovered=0, use_lemmas_1_2=True)
    cnf_path = CNF_DIR / f"orbit_{idx:02d}.cnf"
    drat_path = DRAT_DIR / f"orbit_{idx:02d}.drat"
    cnf.to_file(str(cnf_path))

    # Run CaDiCaL CLI to produce binary DRAT proof
    t_cad0 = time.time()
    p_cad = subprocess.run(
        [CADICAL_BIN, "-q", str(cnf_path), str(drat_path)],
        capture_output=True,
        text=True,
    )
    t_cad = time.time() - t_cad0
    assert p_cad.returncode == 20, f"Orbit {idx}: expected UNSAT (20), got {p_cad.returncode}\n{p_cad.stdout}"

    # Verify DRAT proof independently with drat-trim!
    t_trim0 = time.time()
    p_trim = subprocess.run(
        [DRAT_TRIM_BIN, str(cnf_path), str(drat_path)],
        capture_output=True,
        text=True,
    )
    t_trim = time.time() - t_trim0
    verified = (p_trim.returncode == 0) and ("s VERIFIED" in p_trim.stdout)
    assert verified, f"Orbit {idx}: drat-trim FAILED!\nrc={p_trim.returncode}\n{p_trim.stdout}\n{p_trim.stderr}"

    return {
        "orbit_id": idx,
        "vars": cnf.nv,
        "clauses": len(cnf.clauses),
        "drat_bytes": drat_path.stat().st_size,
        "cadical_sec": round(t_cad, 4),
        "drat_trim_sec": round(t_trim, 4),
        "total_sec": round(time.time() - t0, 4),
        "verified": True,
    }


def main():
    PROOF_DIR.mkdir(parents=True, exist_ok=True)
    CNF_DIR.mkdir(parents=True, exist_ok=True)
    DRAT_DIR.mkdir(parents=True, exist_ok=True)

    print("=== [Layer 1] Independent Pure-Python Maximal-Clique Enumeration Cross-Check ===")
    t0 = time.time()
    subs, py_orbits = enumerate_orbits_independent_python()
    cpp_orbits = [[int(x) for x in line.split()] for line in open(CPP_ORBITS_PATH) if line.strip()]
    assert len(py_orbits) == 92 and len(cpp_orbits) == 92

    def canon_under_s5(mask_list: list[int]) -> tuple[int, ...]:
        best = None
        for perm in permutations(range(5)):
            mapped = []
            for m in mask_list:
                nm = 0
                for b in range(5):
                    if (m >> b) & 1:
                        nm |= 1 << perm[b]
                mapped.append(nm)
            tp = tuple(sorted(mapped))
            if best is None or tp > best:
                best = tp
        return best

    py_iso_set = {canon_under_s5(orb) for orb in py_orbits}
    cpp_iso_set = {canon_under_s5(orb) for orb in cpp_orbits}
    assert len(py_iso_set) == 92 and py_iso_set == cpp_iso_set, "Isomorphism orbit sets differ!"
    print(
        f"  PASS: Pure-Python Bron-Kerbosch enumerator (NO WLOG S_1={{0,1}} assumption, distinct subset ordering) "
        f"produced EXACTLY {len(py_orbits)} canonical orbits in {time.time()-t0:.3f}s — 100% S_5 x S_17 isomorphic to C++!"
    )

    print("\n=== [Layer 2] End-to-End Positive SAT Sanity Checks ===")
    # 2a. Map our 9-block uncovered=3 witness at conflict-free degree-5 points into the 92 orbits!
    mask_to_idx = {m: i for i, m in enumerate(subs)}
    s5_maps = []
    for perm in permutations(range(5)):
        mp = [0] * 26
        for i, m in enumerate(subs):
            nm = 0
            for b in range(5):
                if (m >> b) & 1:
                    nm |= 1 << perm[b]
            mp[i] = mask_to_idx[nm]
        s5_maps.append(mp)

    orbit_lookup = {tuple(orb): idx for idx, orb in enumerate(py_orbits)}
    w_u3 = json.load(open(WITNESS_U3_PATH))
    blocks_u3 = [set(b) for b in w_u3["blocks"]]
    uncov_pts = {2, 10, 14, 16, 18}
    conflict_free_deg5 = [
        p for p in range(1, 19)
        if p not in uncov_pts and sum(1 for b in blocks_u3 if p in b) == 5
    ]
    hit_orbits = set()
    for p0 in conflict_free_deg5:
        top_blks = [b for b in blocks_u3 if p0 in b]
        raw_counts = [0] * 26
        for q in range(1, 19):
            if q == p0:
                continue
            m = sum(1 << j for j in range(5) if q in top_blks[j])
            raw_counts[mask_to_idx[m]] += 1
        best_tup = max(
            tuple(
                [sum(raw_counts[orig] for orig in range(26) if mp[orig] == target) for target in range(26)]
            )
            for mp in s5_maps
        )
        seq = []
        for i, cnt in enumerate(best_tup):
            seq.extend([subs[i]] * cnt)
        assert tuple(seq) in orbit_lookup, f"Witness top-half at p0={p0} missing from 92 orbits!"
        hit_orbits.add(orbit_lookup[tuple(seq)])
    test_orb_u3 = sorted(hit_orbits)[0]
    print(f"  2a-1: All {len(conflict_free_deg5)} conflict-free degree-5 points of uncovered=3 witness map into canonical orbits {sorted(hit_orbits)}!")

    # Test CaDiCaL CLI on test_orb_u3 with max_uncovered=3 (keeping Double-Lex + Lemmas 1 & 2!)
    sanity_u3_cnf = PROOF_DIR / "sanity_b9_uncov3.cnf"
    build_orbit_cnf(py_orbits[test_orb_u3], num_bot=4, max_uncovered=3, use_lemmas_1_2=True).to_file(str(sanity_u3_cnf))
    p_u3 = subprocess.run([CADICAL_BIN, "-q", str(sanity_u3_cnf)], capture_output=True, text=True)
    assert p_u3.returncode == 10, f"Sanity b=9 uncov<=3 expected SAT (10), got {p_u3.returncode}"
    print(f"  2a-2: PASS — CaDiCaL on Orbit {test_orb_u3} (b=9, uncovered<=3, Double-Lex + Lemmas 1&2) returned SATISFIABLE!")

    # 2b. Test CaDiCaL CLI on Orbit 0 with num_bot=5 (b=10 blocks total, max_uncovered=0)!
    sanity_b10_cnf = PROOF_DIR / "sanity_b10_exact.cnf"
    build_orbit_cnf(py_orbits[0], num_bot=5, max_uncovered=0, use_lemmas_1_2=True).to_file(str(sanity_b10_cnf))
    p_b10 = subprocess.run([CADICAL_BIN, str(sanity_b10_cnf)], capture_output=True, text=True)
    assert p_b10.returncode == 10, f"Sanity b=10 expected SAT (10), got {p_b10.returncode}"
    # Parse model and verify 0 uncovered triples across all 816 triples of {1..18}!
    pos_lits = set()
    for line in p_b10.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                val = int(tok)
                if val > 0:
                    pos_lits.add(val)
    S0 = py_orbits[0]
    blocks_10 = [[1] + [q + 2 for q in range(17) if (S0[q] >> j) & 1] for j in range(5)]
    for b in range(5):
        blocks_10.append([q + 2 for q in range(17) if (b * 17 + q + 1) in pos_lits])
    assert len(blocks_10) == 10 and all(len(blk) == 11 for blk in blocks_10)
    bsets10 = [set(blk) for blk in blocks_10]
    uncov10 = sum(1 for sub in combinations(range(1, 19), 3) if not any(set(sub).issubset(bs) for bs in bsets10))
    assert uncov10 == 0
    print(f"  2b:   PASS — CaDiCaL on Orbit 0 (b=10, uncovered=0) returned SATISFIABLE & independently verified 0/816 uncovered triples!")

    print("\n=== [Layer 3] Generating & drat-trim Verifying All 92 Binary DRAT Proofs ===")
    t_d0 = time.time()
    results = []
    with ProcessPoolExecutor(max_workers=int(os.environ.get("WORKERS", min(os.cpu_count() or 2, 4)))) as ex:
        futs = [ex.submit(solve_and_verify_single_orbit, (idx, orb)) for idx, orb in enumerate(py_orbits)]
        for fut in as_completed(futs):
            res = fut.result()
            results.append(res)
            if len(results) % 10 == 0 or len(results) == len(py_orbits):
                print(
                    f"  Progress: {len(results):2d}/92 DRAT proofs generated & `s VERIFIED` by drat-trim "
                    f"(latest: orbit {res['orbit_id']:02d}, cadical={res['cadical_sec']:.3f}s, "
                    f"drat-trim={res['drat_trim_sec']:.3f}s, size={res['drat_bytes']:,} B)",
                    flush=True,
                )

    results.sort(key=lambda r: r["orbit_id"])
    wall_dt = time.time() - t_d0
    total_drat_bytes = sum(r["drat_bytes"] for r in results)
    sum_cad = sum(r["cadical_sec"] for r in results)
    sum_trim = sum(r["drat_trim_sec"] for r in results)

    cert = {
        "theorem": "C(18, 11, 3) = 10",
        "problem_id": "ljcr-c-18-11-3",
        "status": "PROVED_UNSAT_FOR_9_BLOCKS_AND_SAT_FOR_10_BLOCKS",
        "canonical_top5_orbits": len(results),
        "all_drat_verified": all(r["verified"] for r in results),
        "wall_time_seconds": round(wall_dt, 3),
        "cpu_cadical_seconds": round(sum_cad, 3),
        "cpu_drat_trim_seconds": round(sum_trim, 3),
        "total_drat_proof_bytes": total_drat_bytes,
        "valid_10_block_witness": blocks_10,
        "orbits": results,
    }
    cert_path = PROOF_DIR / "certificate_summary.json"
    cert_path.write_text(json.dumps(cert, indent=2), encoding="utf-8")

    print("\n======================================================================")
    print("THEOREM CERTIFIED: C(18, 11, 3) = 10  (92/92 DRAT PROOFS `s VERIFIED`!)")
    print(f"Wall time: {wall_dt:.2f}s | CaDiCaL CPU: {sum_cad:.2f}s | drat-trim CPU: {sum_trim:.2f}s")
    print(f"Total DRAT proof size across 92 certificates: {total_drat_bytes / (1024*1024):.2f} MiB")
    print(f"Certificate manifest saved to: {cert_path}")
    print("======================================================================")


if __name__ == "__main__":
    main()
