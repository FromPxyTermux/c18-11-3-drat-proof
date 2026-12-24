#!/usr/bin/env python3
"""
Zero-trust link-decomposition SAT/DRAT prover for covering designs C(v, k, t).

For parameters (v, k, t, L, r) satisfying:
  (i)  No (v-1, k-1, t-1)-covering with r-1 blocks (checked by Schönheim arithmetic or DRAT).
  (ii) (r + 1) * v > k * L (pigeonhole forces some point p0 of exact degree r).
  (iii) Complete list c_1..c_N of canonical S_r-orbits of (v-1, k-1, t-1)-coverings with r blocks,
        certified with ZERO trust in the enumerator via Phi_list UNSAT + CaDiCaL DRAT + drat-trim!
  (iv) Dual-encoder (Encoder A: Sinz seqcounter; Encoder B: Totalizer) extension refutations
       Phi_ext(v, k, t, L, r | c_i) UNSAT + CaDiCaL DRAT + drat-trim!
  (v)  Positive control: verify Phi_ext at L_known (SAT -> valid covering) and full brute-force
       check of every t-subset for explicit coverings.

Convention:
  - In link files from enum_links.cpp, each token is `comp_mask:count` where comp_mask has bit j = 1
    iff block j MISSES the point (incidence Z[q, j] = 0).
  - In ALL SAT formulas here, Boolean variable Z[q, j] = 1 iff point q IS IN block j.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import os
import shutil
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Cadical195

CADICAL_BIN = os.environ.get("CADICAL_BIN") or shutil.which("cadical") or "cadical"
DRAT_TRIM = os.environ.get("DRAT_TRIM_BIN") or shutil.which("drat-trim") or "/tmp/drat-trim/drat-trim"


def schonheim(v: int, k: int, t: int) -> int:
    if t <= 0:
        return 1
    val = 1
    for i in range(t - 1, -1, -1):
        val = math.ceil((v - i) * val / (k - i))
    return val


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_links_file(path: Path, r: int, n: int, m: int, s: int) -> List[List[Tuple[int, int]]]:
    """Parse links file and independently verify every listed class is a valid (n,m,s)-covering with r blocks."""
    classes: List[List[Tuple[int, int]]] = []
    full_mask = (1 << r) - 1
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        pairs: List[Tuple[int, int]] = []
        total_pts = 0
        col_zeros = [0] * r
        for tok in line.split():
            mk_s, cnt_s = tok.split(":")
            mk, cnt = int(mk_s), int(cnt_s)
            assert cnt > 0
            assert 0 <= mk < full_mask
            pairs.append((mk, cnt))
            total_pts += cnt
            for j in range(r):
                if (mk >> j) & 1:
                    col_zeros[j] += cnt
        assert total_pts == n, f"Expected {n} points, got {total_pts}"
        assert all(z == n - m for z in col_zeros), f"Bad col_zeros {col_zeros}, expected {n - m}"
        # Verify covering property: no <= s distinct masks in support union to full_mask
        supp = [mk for mk, _ in pairs]
        for sz in range(1, min(s, len(supp)) + 1):
            for comb in itertools.combinations(supp, sz):
                u = 0
                for mk in comb:
                    u |= mk
                assert u != full_mask, f"Invalid link class: {comb} unions to full_mask"
        classes.append(pairs)
    return classes


def link_to_rows_inc(cls: Sequence[Tuple[int, int]], r: int) -> List[Tuple[int, ...]]:
    """Expand complement-mask count vector to sorted list of incidence row tuples (1 = in block)."""
    rows: List[Tuple[int, ...]] = []
    for mk, cnt in cls:
        inc = tuple(0 if ((mk >> j) & 1) else 1 for j in range(r))
        rows.extend([inc] * cnt)
    rows.sort()  # preceq-nondecreasing!
    return rows


def is_col_nondec(rows: Sequence[Tuple[int, ...]], r: int) -> bool:
    for j in range(r - 1):
        c1 = [row[j] for row in rows]
        c2 = [row[j + 1] for row in rows]
        if c1 > c2:
            return False
    return True


def doubly_lex_images(cls: Sequence[Tuple[int, int]], r: int) -> List[Tuple[Tuple[int, ...], ...]]:
    """Return all distinct D in Im^o(cls) = { sort(M_cls * sigma) : sigma in S_r, cols nondecreasing }."""
    base_rows = link_to_rows_inc(cls, r)
    # Deduplicate by actual row tuples after column permutation and sorting
    seen = set()
    images: List[Tuple[Tuple[int, ...], ...]] = []
    for perm in itertools.permutations(range(r)):
        # perm maps new_col -> old_col (or old_col -> new_col, equivalent over all S_r)
        perm_rows = tuple(sorted(tuple(row[perm[j]] for j in range(r)) for row in base_rows))
        if perm_rows in seen:
            continue
        if is_col_nondec(perm_rows, r):
            seen.add(perm_rows)
            images.append(perm_rows)
    return images


def add_vec_leq_direct(cnf: CNF, pool: IDPool, a: Sequence[int], b: Sequence[int]) -> None:
    """
    Encoder A lex constraint: binary vector a <=_lex b (index 0 most significant).
    Uses eq_i variables: eq_0 = True; eq_{i+1} <-> eq_i & (a_i == b_i);
    if eq_i then (¬a_i | b_i).
    """
    L = len(a)
    if L == 0:
        return
    # At i = 0: a[0] <= b[0]
    cnf.append([-a[0], b[0]])
    if L == 1:
        return
    prev_eq = pool.id(f"lexA_{id(a)}_{id(b)}_0_{a[0]}_{b[0]}")
    # prev_eq <-> (a[0] == b[0]) -- only need forward implication (a[0]==b[0] => prev_eq)
    # Wait: sound exact implication: if a[0] and b[0] are equal, prev_eq must be True!
    cnf.append([-a[0], -b[0], prev_eq])
    cnf.append([a[0], b[0], prev_eq])
    for i in range(1, L):
        # if prev_eq then a[i] <= b[i]
        cnf.append([-prev_eq, -a[i], b[i]])
        if i + 1 < L:
            cur_eq = pool.id(f"lexA_{i}_{prev_eq}_{a[i]}_{b[i]}")
            # (prev_eq & a[i] == b[i]) => cur_eq
            cnf.append([-prev_eq, -a[i], -b[i], cur_eq])
            cnf.append([-prev_eq, a[i], b[i], cur_eq])
            prev_eq = cur_eq


def add_vec_leq_alt(cnf: CNF, pool: IDPool, a: Sequence[int], b: Sequence[int]) -> None:
    """
    Encoder B independent lex constraint: binary vector a <=_lex b (index 0 most significant).
    Uses strict-less witnesses lt_i:
      lt_0 <-> (~a[0] & b[0])
      for i >= 1: a[i] <= b[i] unless some earlier j < i had ~a[j] & b[j].
    Equivalently: prefix_lt[i] = OR_{j < i} (~a[j] & b[j])
      - prefix_lt[0] = none (so ¬a[0] | b[0])
      - for i >= 1: ¬a[i] | b[i] | prefix_lt[i]
      - if a[i] & ~b[i] then prefix_lt[i]
      - prefix_lt[i+1] => prefix_lt[i] | (~a[i] & b[i])
        i.e., (~prefix_lt[i+1] | prefix_lt[i] | ~a[i]) and (~prefix_lt[i+1] | prefix_lt[i] | b[i]).
    Check soundness:
      Suppose a >_lex b, first diff at k so a[0..k-1]==b[0..k-1], a[k]=1, b[k]=0.
      Then at i=k: ¬a[k] | b[k] | prefix_lt[k] forces prefix_lt[k]=True.
      By reverse induction, at every j < k, a[j]==b[j], so either (a[j]=b[j]=1 -> ~a[j]=0)
      or (a[j]=b[j]=0 -> b[j]=0), so one of (~prefix_lt[j+1] | prefix_lt[j] | ~a[j]) or
      (~prefix_lt[j+1] | prefix_lt[j] | b[j]) forces prefix_lt[j]=True!
      At j=0: (~prefix_lt[1] | ~a[0]) and (~prefix_lt[1] | b[0]) force ~a[0] & b[0], contradicting a[0]==b[0]!
      Conversely, if a <=_lex b, either a==b (set all prefix_lt=False) or first diff at k has a[k]=0, b[k]=1
      (set prefix_lt[i]=False for i<=k and prefix_lt[i]=True for i>k). Exact!
    """
    L = len(a)
    if L == 0:
        return
    cnf.append([-a[0], b[0]])
    if L == 1:
        return
    p = pool.id(f"lexB_p_1_{a[0]}_{b[0]}")
    # p => (~a[0] & b[0])
    cnf.append([-p, -a[0]])
    cnf.append([-p, b[0]])
    for i in range(1, L):
        cnf.append([p, -a[i], b[i]])
        if i + 1 < L:
            np = pool.id(f"lexB_p_{i+1}_{p}_{a[i]}_{b[i]}")
            # np => p | (~a[i] & b[i])
            cnf.append([-np, p, -a[i]])
            cnf.append([-np, p, b[i]])
            p = np


def build_phi_list(
    n: int,
    m: int,
    s: int,
    r: int,
    classes: Sequence[Sequence[Tuple[int, int]]],
    encoder: str = "A",
) -> Tuple[CNF, List[List[int]], int]:
    """
    Build Requeijo's completeness CNF Phi_list(n, m, s, r | classes).
    Incidence matrix Z in {0,1}^{n x r}, Z[q][j] = 1 iff point q is in block j.
    Returns (cnf, Z_vars, num_blocked_images).
    """
    pool = IDPool()
    cnf = CNF()
    Z = [[pool.id(f"Z_{q}_{j}") for j in range(r)] for q in range(n)]

    enc_card = EncType.seqcounter if encoder == "A" else EncType.totalizer
    lex_fn = add_vec_leq_direct if encoder == "A" else add_vec_leq_alt

    # (1) Every column has exact weight m
    for j in range(r):
        col = [Z[q][j] for q in range(n)]
        clauses = CardEnc.equals(lits=col, bound=m, vpool=pool, encoding=enc_card)
        cnf.extend(clauses.clauses)

    # Sound Schönheim degree lower bound on each row: d_q >= schonheim(n-1, m-1, s-1)
    r_min = schonheim(n - 1, m - 1, s - 1)
    max_zeros = r - r_min
    if max_zeros < r:
        # At most max_zeros zeros per row -> every (max_zeros + 1) columns in row q contain at least one 1
        if math.comb(r, max_zeros + 1) <= 64:
            for q in range(n):
                for comb in itertools.combinations(range(r), max_zeros + 1):
                    cnf.append([Z[q][j] for j in comb])
        else:
            for q in range(n):
                clauses = CardEnc.atleast(lits=Z[q], bound=r_min, vpool=pool, encoding=enc_card)
                cnf.extend(clauses.clauses)

    # (2) Every s-subset of rows shares at least one common 1-column
    for tup in itertools.combinations(range(n), s):
        cov_lits = []
        for j in range(r):
            a = pool.id(f"cov_{tup}_{j}")
            for q in tup:
                cnf.append([-a, Z[q][j]])
            cov_lits.append(a)
        cnf.append(cov_lits)

    # (3) Rows preceq-nondecreasing
    for q in range(n - 1):
        lex_fn(cnf, pool, Z[q], Z[q + 1])

    # (4) Columns preceq-nondecreasing
    for j in range(r - 1):
        lex_fn(cnf, pool, [Z[q][j] for q in range(n)], [Z[q][j + 1] for q in range(n)])

    # (5) Block every D in Im^o(c_i) via exact full-matrix blocking clause
    total_blocked = 0
    for cls in classes:
        imgs = doubly_lex_images(cls, r)
        for D in imgs:
            # Assert Z != D: disjunction over all (q, j) of (¬Z[q,j] if D[q][j]==1 else Z[q,j])
            cl = [-Z[q][j] if D[q][j] == 1 else Z[q][j] for q in range(n) for j in range(r)]
            cnf.append(cl)
            total_blocked += 1

    return cnf, Z, total_blocked


def build_phi_ext(
    v: int,
    k: int,
    t: int,
    L: int,
    r: int,
    cls: Sequence[Tuple[int, int]],
    encoder: str = "A",
    use_sym_break: bool = True,
) -> Tuple[CNF, List[List[int]], int, int]:
    """
    Build Requeijo's extension CNF Phi_ext(v, k, t, L, r | cls).
    Row 0 is anchored to blocks 0..r-1 (so 0 in all free blocks r..L-1).
    Rows 1..v-1 have fixed incidence f_q (preceq-nondecreasing) on columns 0..r-1.
    Free variables: X[q][f] for q in 0..v-2 (representing point q+1), f in 0..L-r-1.
    Returns (cnf, X_vars, num_uncovered_tsets, num_row_groups).
    """
    n = v - 1
    free = L - r
    rows_inc = link_to_rows_inc(cls, r)
    # Build complement bitmask on link columns for fast uncovered t-set test
    link_masks = []
    link_degs = []
    for row in rows_inc:
        mk = 0
        d = 0
        for j, val in enumerate(row):
            if val == 1:
                mk |= (1 << j)
                d += 1
        link_masks.append(mk)
        link_degs.append(d)

    pool = IDPool()
    cnf = CNF()
    X = [[pool.id(f"X_{q}_{f}") for f in range(free)] for q in range(n)]

    enc_card = EncType.seqcounter if encoder == "A" else EncType.totalizer
    lex_fn = add_vec_leq_direct if encoder == "A" else add_vec_leq_alt

    # (c) Each free column has exact weight k (row 0 has 0 in free columns)
    for f in range(free):
        col = [X[q][f] for q in range(n)]
        clauses = CardEnc.equals(lits=col, bound=k, vpool=pool, encoding=enc_card)
        cnf.extend(clauses.clauses)

    # (e) Every row q+1 has total degree >= r -> at least (r - link_degs[q]) ones in free columns
    for q in range(n):
        need = r - link_degs[q]
        if need > 0:
            if need == free:
                for f in range(free):
                    cnf.append([X[q][f]])
            elif math.comb(free, free - need + 1) <= 16:
                for comb in itertools.combinations(range(free), free - need + 1):
                    cnf.append([X[q][f] for f in comb])
            else:
                clauses = CardEnc.atleast(lits=X[q], bound=need, vpool=pool, encoding=enc_card)
                cnf.extend(clauses.clauses)

    # (d) Every t-subset of {1..v-1} NOT covered by link columns 0..r-1 must be covered by some free column
    # (Note: every t-subset containing point 0 is already covered by the link since link is a (v-1,k-1,t-1)-covering!)
    num_uncov = 0
    for tup in itertools.combinations(range(n), t):
        common = link_masks[tup[0]]
        for idx in range(1, t):
            common &= link_masks[tup[idx]]
            if common == 0:
                break
        if common != 0:
            continue
        num_uncov += 1
        if free == 1:
            for q in tup:
                cnf.append([X[q][0]])
        else:
            cov_lits = []
            for f in range(free):
                a = pool.id(f"ecov_{num_uncov}_{f}")
                for q in tup:
                    cnf.append([-a, X[q][f]])
                cov_lits.append(a)
            cnf.append(cov_lits)

    # Group identical link rows
    groups = []
    i = 0
    while i < n:
        j = i + 1
        while j < n and rows_inc[j] == rows_inc[i]:
            j += 1
        groups.append((i, j))
        i = j

    if use_sym_break:
        # (f) Class-wise row lex ordering ONLY within identical link-row groups!
        for i, j in groups:
            for q in range(i, j - 1):
                lex_fn(cnf, pool, X[q], X[q + 1])

        # (g) Free column lex ordering ONLY among free columns 0..free-1!
        for f in range(free - 1):
            lex_fn(cnf, pool, [X[q][f] for q in range(n)], [X[q][f + 1] for q in range(n)])

    return cnf, X, num_uncov, len(groups)


def run_cadical_and_drat_trim(
    cnf_path: Path,
    drat_path: Path,
    timeout_sec: int = 120,
    trim_timeout_sec: int = 180,
) -> Dict[str, object]:
    t0 = time.time()
    proc = subprocess.run(
        [CADICAL_BIN, "--binary", str(cnf_path), str(drat_path)],
        capture_output=True,
        text=True,
        timeout=timeout_sec,
    )
    solve_time = time.time() - t0
    if proc.returncode == 10:
        return {"status": "SAT", "solve_time": solve_time, "stdout": proc.stdout[-1000:]}
    if proc.returncode != 20:
        raise RuntimeError(f"cadical returned {proc.returncode} on {cnf_path}: {proc.stdout}\n{proc.stderr}")

    drat_bytes = drat_path.stat().st_size
    t1 = time.time()
    tproc = subprocess.run(
        [DRAT_TRIM, str(cnf_path), str(drat_path)],
        capture_output=True,
        text=True,
        timeout=trim_timeout_sec,
    )
    trim_time = time.time() - t1
    verified = ("s VERIFIED" in tproc.stdout) and (tproc.returncode == 0)
    if not verified:
        raise RuntimeError(f"drat-trim FAILED on {cnf_path}:\n{tproc.stdout}\n{tproc.stderr}")
    return {
        "status": "UNSAT",
        "verified": True,
        "solve_time": round(solve_time, 3),
        "trim_time": round(trim_time, 3),
        "drat_bytes": drat_bytes,
        "cnf_sha256": sha256_file(cnf_path),
        "drat_sha256": sha256_file(drat_path),
    }


def verify_covering_bruteforce(v: int, k: int, t: int, blocks: Sequence[Sequence[int]]) -> Tuple[bool, int]:
    """Pure-Python independent verifier checking every single t-subset of {0..v-1}."""
    bmasks = []
    for b in blocks:
        s = set(b)
        if len(s) != k or any(x < 0 or x >= v for x in s):
            raise ValueError(f"Invalid block {b}")
        mk = 0
        for x in s:
            mk |= (1 << x)
        bmasks.append(mk)
    uncov = 0
    for tup in itertools.combinations(range(v), t):
        tm = 0
        for x in tup:
            tm |= (1 << x)
        if not any((bm & tm) == tm for bm in bmasks):
            uncov += 1
    return (uncov == 0), uncov


def decode_ext_solution(v: int, r: int, L: int, cls: Sequence[Tuple[int, int]], X: List[List[int]], model: Sequence[int]) -> List[List[int]]:
    pos = {lit for lit in model if lit > 0}
    rows_inc = link_to_rows_inc(cls, r)
    blocks: List[List[int]] = [[] for _ in range(L)]
    for j in range(r):
        blocks[j].append(0)
        for q in range(v - 1):
            if rows_inc[q][j] == 1:
                blocks[j].append(q + 1)
    for f in range(L - r):
        for q in range(v - 1):
            if X[q][f] in pos:
                blocks[r + f].append(q + 1)
    return blocks


def test_one_orbit_worker(args):
    v, k, t, L, r, idx, cls, out_dir_str, timeout_sec = args
    out_dir = Path(out_dir_str)
    res = {"orbit": idx, "enc": {}}
    for enc in ("A", "B"):
        cnf, X, num_uncov, ng = build_phi_ext(v, k, t, L, r, cls, encoder=enc)
        cnf_path = out_dir / f"ext_{idx:03d}_enc{enc}.cnf"
        drat_path = out_dir / f"ext_{idx:03d}_enc{enc}.drat"
        cnf.to_file(str(cnf_path))
        rinfo = run_cadical_and_drat_trim(cnf_path, drat_path, timeout_sec=timeout_sec)
        rinfo["num_vars"] = cnf.nv
        rinfo["num_clauses"] = len(cnf.clauses)
        rinfo["num_uncov_tsets"] = num_uncov
        rinfo["num_groups"] = ng
        res["enc"][enc] = rinfo
        if rinfo["status"] == "SAT":
            # Re-solve with PySAT to extract witness
            with Cadical195(bootstrap_with=cnf.clauses) as sv:
                assert sv.solve()
                blks = decode_ext_solution(v, r, L, cls, X, sv.get_model())
                ok, uncov = verify_covering_bruteforce(v, k, t, blks)
                rinfo["witness_verified"] = ok
                rinfo["witness_uncov"] = uncov
                rinfo["witness_blocks"] = blks
    return res


def prove_cell(
    v: int,
    k: int,
    t: int,
    L: int,
    r: int,
    links_file: Path,
    out_dir: Path,
    skip_phi_list: bool = False,
    list_timeout: int = 180,
    ext_timeout: int = 120,
    workers: int = 4,
    pos_control_L: int | None = None,
) -> Dict[str, object]:
    out_dir.mkdir(parents=True, exist_ok=True)
    n, m, s = v - 1, k - 1, t - 1

    sch_r = schonheim(n, m, s)
    assert r == sch_r, f"Expected r={sch_r}, got {r}"
    assert (r + 1) * v > k * L, f"Pigeonhole fails: {(r+1)*v} <= {k*L}"
    min_deg_r_pts = (r + 1) * v - k * L

    classes = parse_links_file(links_file, r, n, m, s)
    print(f"[{v},{k},{t} L={L} r={r}] Schönheim link lb={sch_r}, pigeonhole >= {min_deg_r_pts} pts of degree {r}, {len(classes)} canonical link class(es)")

    summary: Dict[str, object] = {
        "v": v, "k": k, "t": t, "L": L, "r": r,
        "link_params": [n, m, s],
        "schonheim_link_lb": sch_r,
        "pigeonhole_lhs": (r + 1) * v,
        "pigeonhole_rhs": k * L,
        "min_points_of_degree_r": min_deg_r_pts,
        "num_link_classes": len(classes),
        "classes": [[f"{mk}:{cnt}" for mk, cnt in c] for c in classes],
    }

    # Step (iii): Zero-trust Phi_list completeness proof + negative control (removing 1 class -> SAT!)
    if not skip_phi_list:
        print(f"  Building Phi_list({n},{m},{s},{r} | {len(classes)} classes)...")
        cnf_list, Z_list, n_blocked = build_phi_list(n, m, s, r, classes, encoder="A")
        list_cnf_path = out_dir / "phi_list.cnf"
        list_drat_path = out_dir / "phi_list.drat"
        cnf_list.to_file(str(list_cnf_path))
        print(f"  Phi_list: {cnf_list.nv} vars, {len(cnf_list.clauses)} clauses, {n_blocked} blocked Im^o matrices")
        list_res = run_cadical_and_drat_trim(list_cnf_path, list_drat_path, timeout_sec=list_timeout)
        list_res["num_vars"] = cnf_list.nv
        list_res["num_clauses"] = len(cnf_list.clauses)
        list_res["num_blocked_images"] = n_blocked
        print(f"  Phi_list: {list_res['status']} verified={list_res.get('verified')} solve={list_res['solve_time']}s trim={list_res.get('trim_time')}s drat={list_res.get('drat_bytes')}B")
        summary["phi_list"] = list_res

        # Negative control: drop class 0 -> Phi_list MUST be SAT!
        if len(classes) >= 1:
            cnf_neg, Z_neg, n_blk_neg = build_phi_list(n, m, s, r, classes[1:], encoder="A")
            with Cadical195(bootstrap_with=cnf_neg.clauses) as sv:
                neg_sat = sv.solve()
            print(f"  Phi_list negative control (drop class 0, blocked={n_blk_neg}): SAT={neg_sat}")
            summary["phi_list_neg_control_sat"] = neg_sat
            assert neg_sat, "Phi_list negative control MUST be SAT!"

    # Step (iv): Dual-encoder Phi_ext refutations
    print(f"  Running dual-encoder Phi_ext on {len(classes)} orbit(s) with {workers} worker(s)...")
    jobs = [(v, k, t, L, r, i, cls, str(out_dir), ext_timeout) for i, cls in enumerate(classes)]
    ext_results = []
    if len(jobs) == 1 or workers == 1:
        for job in jobs:
            r_i = test_one_orbit_worker(job)
            ext_results.append(r_i)
            print(f"    orbit {r_i['orbit']}: A={r_i['enc']['A']['status']}({r_i['enc']['A']['solve_time']}s, {r_i['enc']['A'].get('drat_bytes',0)}B) B={r_i['enc']['B']['status']}({r_i['enc']['B']['solve_time']}s, {r_i['enc']['B'].get('drat_bytes',0)}B)")
    else:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(test_one_orbit_worker, job) for job in jobs]
            for fut in as_completed(futs):
                r_i = fut.result()
                ext_results.append(r_i)
                print(f"    orbit {r_i['orbit']}: A={r_i['enc']['A']['status']}({r_i['enc']['A']['solve_time']}s) B={r_i['enc']['B']['status']}({r_i['enc']['B']['solve_time']}s)")
    ext_results.sort(key=lambda x: x["orbit"])
    summary["phi_ext"] = ext_results
    all_unsat = all(
        x["enc"]["A"]["status"] == "UNSAT" and x["enc"]["A"].get("verified")
        and x["enc"]["B"]["status"] == "UNSAT" and x["enc"]["B"].get("verified")
        for x in ext_results
    )
    summary["all_ext_dual_verified_unsat"] = all_unsat

    # Step (v): Positive control at pos_control_L (same exact encoder, bounded timeout!)
    if pos_control_L is not None:
        print(f"  Running positive control at L={pos_control_L} (extending orbit 0, 30s cap)...")
        pos_res = {}
        for enc in ("A", "B"):
            cnf_p, X_p, n_unc, ng = build_phi_ext(v, k, t, pos_control_L, r, classes[0], encoder=enc)
            p_cnf = out_dir / f"pos_L{pos_control_L}_enc{enc}.cnf"
            cnf_p.to_file(str(p_cnf))
            try:
                proc = subprocess.run([CADICAL_BIN, str(p_cnf)], capture_output=True, text=True, timeout=30)
                if proc.returncode == 10:
                    model = [int(x) for ln in proc.stdout.splitlines() if ln.startswith("v ") for x in ln[2:].split() if x != "0"]
                    blks = decode_ext_solution(v, r, pos_control_L, classes[0], X_p, model)
                    ok, uncov = verify_covering_bruteforce(v, k, t, blks)
                    pos_res[enc] = {"status": "SAT", "verified_covering": ok, "uncovered": uncov, "blocks": blks}
                    print(f"    pos control L={pos_control_L} enc{enc}: SAT, valid={ok}, uncov={uncov}")
                elif proc.returncode == 20:
                    pos_res[enc] = {"status": "UNSAT"}
                    print(f"    pos control L={pos_control_L} enc{enc}: UNSAT (note: orbit 0 might not extend to {pos_control_L})")
                else:
                    pos_res[enc] = {"status": f"EXIT_{proc.returncode}"}
            except subprocess.TimeoutExpired:
                pos_res[enc] = {"status": "TIMEOUT"}
                print(f"    pos control L={pos_control_L} enc{enc}: TIMEOUT (30s)")
        summary["positive_control"] = pos_res

    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("--v", type=int, required=True)
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--t", type=int, required=True)
    ap.add_argument("--L", type=int, required=True)
    ap.add_argument("--r", type=int, required=True)
    ap.add_argument("--links", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--skip-phi-list", action="store_true")
    ap.add_argument("--list-timeout", type=int, default=180)
    ap.add_argument("--ext-timeout", type=int, default=120)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--pos-L", type=int, default=None)
    args = ap.parse_args()
    prove_cell(
        args.v, args.k, args.t, args.L, args.r, args.links, args.out,
        skip_phi_list=args.skip_phi_list,
        list_timeout=args.list_timeout,
        ext_timeout=args.ext_timeout,
        workers=args.workers,
        pos_control_L=args.pos_L,
    )
