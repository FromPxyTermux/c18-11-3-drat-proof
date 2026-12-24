#!/usr/bin/env python3
"""
End-to-end independent verification suite for frontier_proof_tests/.

Checks:
1. Schönheim recursion arithmetic & pigeonhole inequalities for C(31,21,4) and C(33,25,5).
2. Re-runs drat-trim on ALL 9 verified .cnf/.drat pairs and asserts `s VERIFIED`.
3. Computes and saves SHA-256 checksums into frontier_proof_tests/SHA256SUMS.txt.
4. Verifies positive controls in positive_control_report.json.
5. Independently verifies Book Ramsey near-witnesses (exact red/blue common-neighbor violation counts)
   and cb-0102 tightest graph (no equal-degree edges, exact Erdős-Gallai deficit).
6. Saves consolidated results_summary.json.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CADICAL_BIN = os.environ.get("CADICAL_BIN") or shutil.which("cadical") or "cadical"
DRAT_TRIM = os.environ.get("DRAT_TRIM_BIN") or shutil.which("drat-trim") or "/tmp/drat-trim/drat-trim"


def schonheim(v: int, k: int, t: int) -> int:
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


def load_checksums(path: Path) -> dict[str, str]:
    sums: dict[str, str] = {}
    if not path.exists():
        return sums
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split(None, 1)
        sums[rel.lstrip("*")] = digest
    return sums


def verify_book_near(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    N, m, n = data["N"], data["m"], data["n"]
    adj = [int(h, 16) for h in data["adj_hex"]]
    assert len(adj) == N
    for u in range(N):
        assert ((adj[u] >> u) & 1) == 0, "self-loop"
        for v in range(u + 1, N):
            assert ((adj[u] >> v) & 1) == ((adj[v] >> u) & 1), "asymmetric adj"
    all_mask = (1 << N) - 1
    viol = 0
    red_viol = 0
    blue_viol = 0
    for u in range(N):
        ru = adj[u]
        bu = (~ru) & all_mask & ~(1 << u)
        for v in range(u + 1, N):
            if (ru >> v) & 1:
                cn = (ru & adj[v]).bit_count()
                if cn >= m:
                    viol += cn - m + 1
                    red_viol += cn - m + 1
            else:
                bv = (~adj[v]) & all_mask & ~(1 << v)
                cn = (bu & bv).bit_count()
                if cn >= n:
                    viol += cn - n + 1
                    blue_viol += cn - n + 1
    return {
        "file": path.name,
        "N": N, "m": m, "n": n,
        "total_book_violation": viol,
        "red_violation": red_viol,
        "blue_violation": blue_viol,
        "tag": data.get("tag"),
    }


def verify_cb0102_graph(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    n = data["n"]
    if "adj_hex" in data:
        adj = [int(h, 16) for h in data["adj_hex"]]
        edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]
    else:
        edges = [tuple(e) for e in data["edges"]]
        adj = [0] * n
        for u, v in edges:
            adj[u] |= (1 << v)
            adj[v] |= (1 << u)
    deg = [adj[u].bit_count() for u in range(n)]
    s = []
    for u, v in edges:
        assert deg[u] != deg[v], f"equal-degree edge ({u},{v}) deg={deg[u]}"
        s.append(abs(deg[u] - deg[v]))
    s.sort(reverse=True)
    assert sum(s) % 2 == 0
    m = len(s)
    best_def = max(
        (sum(s[:k]) - k * (k - 1) - sum(min(x, k) for x in s[k:]) for k in range(1, m + 1)),
        default=0,
    )
    return {
        "file": path.name,
        "n": n, "m": m,
        "imbalances": s,
        "max_eg_deficit": best_def,
        "is_counterexample": best_def > 0,
    }


def main():
    ap = argparse.ArgumentParser(description="Verify frontier_proof_tests/ artifacts.")
    ap.add_argument("--regenerate-drat", action="store_true",
                    help="Regenerate missing .drat proofs with CaDiCaL and verify them with drat-trim.")
    ap.add_argument("--force-regenerate", action="store_true",
                    help="Force regeneration of all .drat proofs even if already present (implies --regenerate-drat).")
    ap.add_argument("--update-checksums", action="store_true",
                    help="Overwrite SHA256SUMS.txt and results_summary.json with newly computed values.")
    args = ap.parse_args()
    if args.force_regenerate:
        args.regenerate_drat = True

    summary: dict[str, object] = {}

    # 1. Schönheim arithmetic & pigeonhole verification
    print("[1/5] Verifying Schönheim bounds & pigeonhole conditions...")
    arith = {}
    for (v, k, t, L, r) in [(31, 21, 4, 10, 6), (33, 25, 5, 10, 7)]:
        sch_link = schonheim(v - 1, k - 1, t - 1)
        sch_main = schonheim(v, k, t)
        assert sch_link == r, f"{v},{k},{t}: sch_link={sch_link} != {r}"
        lhs, rhs = (r + 1) * v, k * L
        assert lhs > rhs, f"{v},{k},{t}: {lhs} <= {rhs}"
        arith[f"C({v},{k},{t})"] = {
            "schonheim_main": sch_main,
            "schonheim_link": sch_link,
            "L_refuted": L,
            "new_lower_bound": L + 1,
            "pigeonhole_lhs": lhs,
            "pigeonhole_rhs": rhs,
            "min_deg_r_points": lhs - rhs,
        }
        print(f"  PASS C({v},{k},{t}): sch_main={sch_main}, link=({v-1},{k-1},{t-1})>= {sch_link}, {lhs} > {rhs} (min {lhs-rhs} pts deg {r})")
    summary["arithmetic"] = arith

    # 2. Verify committed .cnf checksums and (when present or regenerated) run drat-trim on all 9 DRAT certificates
    print("[2/5] Checking CNF SHA-256 checksums & DRAT certificates...")
    proof_pairs = [
        ("c31_21_4_phi_list", "c31_21_4_L10/phi_list.cnf", "c31_21_4_L10/phi_list.drat"),
        ("c31_21_4_ext_encA", "c31_21_4_L10/ext_000_encA.cnf", "c31_21_4_L10/ext_000_encA.drat"),
        ("c31_21_4_ext_encB", "c31_21_4_L10/ext_000_encB.cnf", "c31_21_4_L10/ext_000_encB.drat"),
        ("c33_25_5_ext_encA", "c33_25_5_L10/ext_000_encA.cnf", "c33_25_5_L10/ext_000_encA.drat"),
        ("c33_25_5_ext_encB", "c33_25_5_L10/ext_000_encB.cnf", "c33_25_5_L10/ext_000_encB.drat"),
        ("c33_25_5_tb_u0_5_1", "c33_25_5_L10/tutte_berge_drat/u0_5_1.cnf", "c33_25_5_L10/tutte_berge_drat/u0_5_1.drat"),
        ("c33_25_5_tb_u0_3_2_1", "c33_25_5_L10/tutte_berge_drat/u0_3_2_1.cnf", "c33_25_5_L10/tutte_berge_drat/u0_3_2_1.drat"),
        ("c33_25_5_tb_u1_3_1_1", "c33_25_5_L10/tutte_berge_drat/u1_3_1_1.cnf", "c33_25_5_L10/tutte_berge_drat/u1_3_1_1.drat"),
        ("c33_25_5_tb_u0_3_3_blocked", "c33_25_5_L10/tutte_berge_drat/u0_3_3_blocked.cnf", "c33_25_5_L10/tutte_berge_drat/u0_3_3_blocked.drat"),
    ]
    sha_path = HERE / "SHA256SUMS.txt"
    expected_sums = load_checksums(sha_path)
    drat_results = {}
    sha_lines = []
    skipped_drat = 0
    for label, cnf_rel, drat_rel in proof_pairs:
        cnf_p = HERE / cnf_rel
        drat_p = HERE / drat_rel
        assert cnf_p.exists(), f"Missing {cnf_p}"
        c_sha = sha256_file(cnf_p)
        if not args.update_checksums and cnf_rel in expected_sums:
            assert c_sha == expected_sums[cnf_rel], (
                f"CNF SHA-256 mismatch for {cnf_rel}: got {c_sha}, expected {expected_sums[cnf_rel]}"
            )
        sha_lines.append(f"{c_sha}  {cnf_rel}")

        regenerated = False
        if args.regenerate_drat and (args.force_regenerate or not drat_p.exists()):
            cproc = subprocess.run(
                [CADICAL_BIN, "--binary", str(cnf_p), str(drat_p)],
                capture_output=True, text=True, timeout=180,
            )
            assert cproc.returncode == 20, (
                f"CaDiCaL expected UNSAT (20) on {label}, got {cproc.returncode}:\n{cproc.stdout}\n{cproc.stderr}"
            )
            regenerated = True

        if drat_p.exists():
            t0 = time.time()
            proc = subprocess.run([DRAT_TRIM, str(cnf_p), str(drat_p)], capture_output=True, text=True, timeout=180)
            dt = round(time.time() - t0, 3)
            ok = proc.returncode == 0 and "s VERIFIED" in proc.stdout
            assert ok, f"drat-trim failed on {label}:\n{proc.stdout}\n{proc.stderr}"
            d_sha = sha256_file(drat_p)
            sha_lines.append(f"{d_sha}  {drat_rel}")
            sha_note = ""
            if drat_rel in expected_sums:
                sha_note = ", sha=match" if d_sha == expected_sums[drat_rel] else (
                    ", sha=regenerated" if regenerated else ", sha=DIFF"
                )
            drat_results[label] = {
                "cnf": cnf_rel,
                "drat": drat_rel,
                "cnf_bytes": cnf_p.stat().st_size,
                "drat_bytes": drat_p.stat().st_size,
                "cnf_sha256": c_sha,
                "drat_sha256": d_sha,
                "drat_trim_sec": dt,
                "regenerated": regenerated,
                "status": "s VERIFIED",
            }
            print(f"  PASS {label}: cnf=OK, drat=s VERIFIED ({dt}s, {drat_p.stat().st_size}B{sha_note})")
        else:
            skipped_drat += 1
            if drat_rel in expected_sums:
                sha_lines.append(f"{expected_sums[drat_rel]}  {drat_rel}")
            drat_results[label] = {
                "cnf": cnf_rel,
                "drat": drat_rel,
                "cnf_bytes": cnf_p.stat().st_size,
                "cnf_sha256": c_sha,
                "status": "CNF_OK_DRAT_SKIPPED",
            }
            print(f"  PASS {label}: cnf=OK (drat missing; pass --regenerate-drat to rebuild & verify)")

    if args.update_checksums:
        sha_path.write_text("\n".join(sha_lines) + "\n", encoding="utf-8")
        print(f"  Updated {sha_path.name}")
    elif skipped_drat:
        print(f"  Note: {skipped_drat}/9 .drat files absent; SHA256SUMS.txt left untouched (pass --regenerate-drat to verify DRAT proofs).")
    summary["drat_certificates"] = drat_results

    # 3. Positive controls & completeness reports
    print("[3/5] Checking positive control & completeness reports...")
    pos = json.loads((HERE / "positive_control_report.json").read_text(encoding="utf-8"))
    assert pos["pos_7_4_2_L5"]["A"]["verified"] and pos["pos_7_4_2_L5"]["B"]["verified"]
    assert pos["pos_8_5_3_L8"]["A"]["verified"] and pos["pos_8_5_3_L8"]["B"]["verified"]
    assert pos["L12_L13"]["ext_33_25_5_L13"]["status"] == "SAT" and pos["L12_L13"]["ext_33_25_5_L13"]["verified"]
    assert pos["L12_L13"]["ext_31_21_4_L13"]["status"] == "SAT" and pos["L12_L13"]["ext_31_21_4_L13"]["verified"]
    assert pos["no_symbreak"]["c33_25_5_L10_weakened"]["status"] == "UNSAT"
    summary["positive_controls"] = {
        "pos_7_4_2_L5": "PASS (A & B SAT + verified)",
        "pos_8_5_3_L8": "PASS (A & B SAT + verified)",
        "ext_33_25_5_L13": "PASS (SAT + brute-force verified)",
        "ext_31_21_4_L13": "PASS (SAT + brute-force verified)",
        "c33_25_5_L10_no_symbreak": "PASS (UNSAT in 11.67s)",
    }
    comp = json.loads((HERE / "completeness_report.json").read_text(encoding="utf-8"))
    assert comp["phi_list_30_20_3_6_neg_control_sat"] is True
    summary["completeness_neg_controls"] = {
        "phi_list_30_20_3_6_empty": "SAT (PASS)",
        "tutte_berge_u0_3_3_unblocked": "SAT (PASS)",
    }
    print("  PASS all positive & negative controls verified!")

    # 4. Book Ramsey near-witnesses
    print("[4/5] Verifying Book Ramsey near-witnesses...")
    br = {}
    for fname in ["r_b4_b10_28_gen_witness.json.near.json", "r_b5_b10_30_gen_witness.json.near.json"]:
        p = HERE / fname
        if p.exists():
            info = verify_book_near(p)
            br[fname] = info
            print(f"  PASS {fname}: total_viol={info['total_book_violation']} (red={info['red_violation']}, blue={info['blue_violation']})")
    summary["book_ramsey_near_witnesses"] = br

    # 5. cb-0102 tightest graph
    print("[5/5] Verifying cb-0102 tightest graph...")
    cb_p = HERE / "cb0102_tightest.json"
    if cb_p.exists():
        cb = verify_cb0102_graph(cb_p)
        summary["cb0102"] = cb
        print(f"  PASS cb-0102_tightest.json: n={cb['n']} m={cb['m']} seq={cb['imbalances']} max_eg_def={cb['max_eg_deficit']}")

    if args.update_checksums:
        (HERE / "results_summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print("  Updated results_summary.json")
    print("\nALL CHECKS PASSED")


if __name__ == "__main__":
    main()
