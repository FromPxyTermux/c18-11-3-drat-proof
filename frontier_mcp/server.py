#!/usr/bin/env python3
"""
Open Math Frontier & Quota Donation MCP Server
Connects donated compute quota units to real, unsolved mathematical frontier
problems from bespokelabsai/conjecture-bench, powered by a compiled C++ (-O3)
combinatorial search engine and independent Python witness verifier.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import time
from datetime import datetime, timezone
from itertools import combinations
from pathlib import Path
from typing import Any

from mcp.server.mcpserver import MCPServer

BASE_DIR = Path(__file__).resolve().parent
DATA_DIR = BASE_DIR / "data"
LEDGER_PATH = DATA_DIR / "ledger.json"
FRONTIER_STATE_PATH = DATA_DIR / "frontier_state.json"
WITNESS_DIR = DATA_DIR / "witnesses"
COMMITTED_WITNESS_DIR = BASE_DIR / "witnesses"
ENGINE_BIN = BASE_DIR / "frontier_engine"
_ENV_BENCH = os.environ.get("CONJECTURE_BENCH_DIR")
if _ENV_BENCH:
    BENCH_FAMILIES_DIR = Path(_ENV_BENCH) / "problems/families"
elif (BASE_DIR.parent / "conjecture-bench/problems/families").exists():
    BENCH_FAMILIES_DIR = BASE_DIR.parent / "conjecture-bench/problems/families"
else:
    BENCH_FAMILIES_DIR = Path("/home/antigravity/conjecture-bench/problems/families")

# Quota cost rates (1 unit = high-speed C++ evaluations)
COVERING_ITERS_PER_UNIT = 100_000
CWC_ITERS_PER_UNIT = 100_000
RAMSEY_ITERS_PER_UNIT = 20_000

mcp = MCPServer("math-quota-verifier")


def _now_iso() -> str:
    return datetime.now(timezone.utc).isoformat()


def _ensure_dirs() -> None:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    WITNESS_DIR.mkdir(parents=True, exist_ok=True)


def _load_json(path: Path, default: dict[str, Any]) -> dict[str, Any]:
    _ensure_dirs()
    if not path.exists():
        return json.loads(json.dumps(default))
    with path.open("r", encoding="utf-8") as f:
        return json.load(f)


def _save_json(path: Path, data: dict[str, Any]) -> None:
    _ensure_dirs()
    tmp = path.with_suffix(".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        json.dump(data, f, ensure_ascii=False, indent=2)
    tmp.replace(path)


DEFAULT_LEDGER: dict[str, Any] = {
    "total_donated": 0,
    "total_consumed": 0,
    "donations": [],
    "consumptions": [],
}

DEFAULT_FRONTIER_STATE: dict[str, Any] = {
    "attempts": {},
    "solved_records": [],
}


def _consume_quota(units: int, task: str, details: str) -> tuple[bool, dict[str, Any]]:
    if units <= 0:
        return False, {"error": "quota_units 必须大于 0"}
    ledger = _load_json(LEDGER_PATH, DEFAULT_LEDGER)
    remaining = ledger["total_donated"] - ledger["total_consumed"]
    if remaining < units:
        return False, {
            "error": "可用捐赠额度不足",
            "requested_units": units,
            "remaining_units": remaining,
            "hint": "请先调用 donate_quota 捐赠额度。",
        }
    ledger["total_consumed"] += units
    ledger["consumptions"].append(
        {
            "timestamp": _now_iso(),
            "task": task,
            "units": units,
            "details": details,
        }
    )
    ledger["consumptions"] = ledger["consumptions"][-100:]
    _save_json(LEDGER_PATH, ledger)
    return True, {
        "remaining_units": ledger["total_donated"] - ledger["total_consumed"],
        "total_donated": ledger["total_donated"],
        "total_consumed": ledger["total_consumed"],
    }


def _find_record(family_dir: str, problem_id: str) -> dict[str, Any] | None:
    path = BENCH_FAMILIES_DIR / family_dir / "records.json"
    if not path.exists():
        return None
    recs = json.loads(path.read_text(encoding="utf-8")).get("records", [])
    for r in recs:
        if r.get("id") == problem_id:
            return r
    return None


@mcp.tool()
def donate_quota(donor: str, units: int, note: str = "") -> dict[str, Any]:
    """
    Donate compute quota units into the open mathematical frontier verification pool.

    Args:
        donor: Name or identifier of the donor.
        units: Number of quota units to donate (> 0).
               1 unit = 100k Covering Design / Constant Weight Code SA steps, or 20k Ramsey edge-flip evaluations.
        note: Optional note or target description.
    """
    if units <= 0:
        return {"ok": False, "error": "捐赠额度 units 必须为正整数"}
    ledger = _load_json(LEDGER_PATH, DEFAULT_LEDGER)
    ledger["total_donated"] += units
    entry = {
        "timestamp": _now_iso(),
        "donor": donor.strip() or "anonymous",
        "units": units,
        "note": note,
    }
    ledger["donations"].append(entry)
    ledger["donations"] = ledger["donations"][-100:]
    _save_json(LEDGER_PATH, ledger)
    return {
        "ok": True,
        "donation": entry,
        "pool": {
            "total_donated": ledger["total_donated"],
            "total_consumed": ledger["total_consumed"],
            "remaining_units": ledger["total_donated"] - ledger["total_consumed"],
        },
    }


@mcp.tool()
def get_quota_status() -> dict[str, Any]:
    """Get current quota donation pool balance and recent donation/consumption logs."""
    ledger = _load_json(LEDGER_PATH, DEFAULT_LEDGER)
    return {
        "total_donated": ledger["total_donated"],
        "total_consumed": ledger["total_consumed"],
        "remaining_units": ledger["total_donated"] - ledger["total_consumed"],
        "recent_donations": ledger["donations"][-10:],
        "recent_consumptions": ledger["consumptions"][-10:],
    }


@mcp.tool()
def list_open_frontiers(
    family: str = "all", limit: int = 10, max_size: int = 45
) -> dict[str, Any]:
    """
    List tractable open frontier problems from bespokelabsai/conjecture-bench,
    sorted by smallest gap between best known construction and theoretical bound.

    Args:
        family: One of 'all', 'covering-design', 'constant-weight-code', 'ramsey-number'.
        limit: Max items per family.
        max_size: Filter tractable parameter sizes (v <= max_size, n <= max_size).
    """
    out: dict[str, Any] = {}
    if family in ("all", "covering-design"):
        recs = json.loads(
            (BENCH_FAMILIES_DIR / "ljcr-covering-designs/records.json").read_text(
                encoding="utf-8"
            )
        )["records"]
        items = []
        for r in recs:
            p, f = r["parameters"], r["frontier"]
            if p["v"] <= max_size and f["best_known"] <= 30:
                items.append(
                    {
                        "id": r["id"],
                        "v": p["v"],
                        "k": p["k"],
                        "t": p["t"],
                        "best_known": f["best_known"],
                        "lower_bound": f["lower_bound"],
                        "target_blocks": f["best_known"] - 1,
                        "gap": f["best_known"] - f["lower_bound"],
                    }
                )
        items.sort(key=lambda x: (x["gap"], x["best_known"], x["v"]))
        out["covering_designs"] = items[:limit]

    if family in ("all", "constant-weight-code"):
        recs = json.loads(
            (BENCH_FAMILIES_DIR / "brouwer-constant-weight-codes/records.json").read_text(
                encoding="utf-8"
            )
        )["records"]
        items = []
        for r in recs:
            p, f = r["parameters"], r["frontier"]
            if p["n"] <= max_size and f["best_known"] <= 40:
                items.append(
                    {
                        "id": r["id"],
                        "n": p["n"],
                        "d": p["d"],
                        "w": p["w"],
                        "best_known": f["best_known"],
                        "upper_bound": f["upper_bound"],
                        "target_codewords": f["best_known"] + 1,
                        "gap": f["upper_bound"] - f["best_known"],
                    }
                )
        items.sort(key=lambda x: (x["gap"], x["best_known"], x["n"]))
        out["constant_weight_codes"] = items[:limit]

    if family in ("all", "ramsey-number"):
        recs = json.loads(
            (BENCH_FAMILIES_DIR / "small-ramsey-numbers/records.json").read_text(
                encoding="utf-8"
            )
        )["records"]
        items = []
        for r in recs:
            f = r.get("frontier", {})
            p = r["parameters"]
            if "upper_bound" in f and f["best_known"] <= 64:
                items.append(
                    {
                        "id": r["id"],
                        "s": p["s"],
                        "t": p["t"],
                        "best_known_lower": f["best_known"],
                        "upper_bound": f["upper_bound"],
                        "target_vertices": f["best_known"],
                        "gap": f["upper_bound"] - f["best_known"],
                    }
                )
        items.sort(key=lambda x: (x["gap"], x["target_vertices"]))
        out["ramsey_numbers"] = items[:limit]

    return {"ok": True, "frontiers": out}


def _update_frontier_attempt(
    problem_id: str,
    kind: str,
    title: str,
    metric_name: str,
    metric_value: int,
    iterations: int,
    solved: bool,
    witness_payload: dict[str, Any],
) -> dict[str, Any]:
    state = _load_json(FRONTIER_STATE_PATH, DEFAULT_FRONTIER_STATE)
    prev = state["attempts"].get(problem_id)
    improved = prev is None or metric_value < prev["best_metric_value"]

    witness_file = WITNESS_DIR / f"{problem_id}.json"
    if improved:
        _save_json(witness_file, witness_payload)

    entry = {
        "problem_id": problem_id,
        "kind": kind,
        "title": title,
        "metric_name": metric_name,
        "best_metric_value": metric_value if improved else prev["best_metric_value"],
        "total_iterations": (prev["total_iterations"] if prev else 0) + iterations,
        "runs": (prev["runs"] if prev else 0) + 1,
        "solved": bool(solved or (prev and prev.get("solved"))),
        "witness_file": str(witness_file),
        "last_updated": _now_iso(),
    }
    state["attempts"][problem_id] = entry
    if solved and problem_id not in [s["problem_id"] for s in state["solved_records"]]:
        state["solved_records"].append(
            {
                "problem_id": problem_id,
                "title": title,
                "timestamp": _now_iso(),
                "witness_file": str(witness_file),
            }
        )
    _save_json(FRONTIER_STATE_PATH, state)
    return {"improved_best": improved, "cumulative_record": entry}


@mcp.tool()
def search_covering_design(
    problem_id: str = "ljcr-c-18-11-3",
    quota_units: int = 10,
    seed: int | None = None,
) -> dict[str, Any]:
    """
    Spend donated quota units to search for a record-breaking Covering Design C(v, k, t)
    with target_blocks = best_known - 1 (from conjecture-bench).

    Args:
        problem_id: ConjectureBench covering design ID (e.g., 'ljcr-c-18-11-3').
        quota_units: Units to spend (1 unit = 100,000 C++ simulated annealing steps).
        seed: Optional PRNG seed.
    """
    rec = _find_record("ljcr-covering-designs", problem_id)
    if not rec:
        return {"ok": False, "error": f"未找到开放问题 {problem_id}"}

    p = rec["parameters"]
    f = rec["frontier"]
    v, k, t = p["v"], p["k"], p["t"]
    target_blocks = f["best_known"] - 1
    iters = quota_units * COVERING_ITERS_PER_UNIT

    ok, quota_info = _consume_quota(
        quota_units,
        f"covering:{problem_id}",
        f"C({v},{k},{t}) target={target_blocks} blocks ({iters:,} SA iters)",
    )
    if not ok:
        return {"ok": False, **quota_info}

    actual_seed = seed if seed is not None else int(time.time_ns() & 0xFFFFFFFF)
    proc = subprocess.run(
        [
            str(ENGINE_BIN),
            "covering",
            str(v),
            str(k),
            str(t),
            str(target_blocks),
            str(iters),
            str(actual_seed),
        ],
        capture_output=True,
        text=True,
        check=True,
    )
    res = json.loads(proc.stdout)
    record_info = _update_frontier_attempt(
        problem_id=problem_id,
        kind="covering_design",
        title=rec["title"],
        metric_name="uncovered_t_subsets",
        metric_value=res["best_uncovered_subsets"],
        iterations=res["iterations"],
        solved=res["solved"],
        witness_payload={
            "problem_id": problem_id,
            "parameters": p,
            "frontier": f,
            "target_blocks": target_blocks,
            "best_uncovered_subsets": res["best_uncovered_subsets"],
            "blocks": res["best_blocks"],
        },
    )
    return {
        "ok": True,
        "problem_id": problem_id,
        "title": rec["title"],
        "published_best_known": f["best_known"],
        "published_lower_bound": f["lower_bound"],
        "target_blocks": target_blocks,
        "total_t_subsets": res["total_t_subsets"],
        "batch_best_uncovered_subsets": res["best_uncovered_subsets"],
        "world_record_broken": res["solved"],
        "iterations": res["iterations"],
        "elapsed_seconds": res["elapsed_seconds"],
        "best_blocks_preview": res["best_blocks"][:3] if not res["solved"] else res["best_blocks"],
        "frontier_status": record_info,
        "quota": quota_info,
    }


@mcp.tool()
def search_constant_weight_code(
    problem_id: str = "aebcw-a-27-14-12",
    quota_units: int = 10,
    seed: int | None = None,
) -> dict[str, Any]:
    """
    Spend donated quota units to search for a record-breaking Constant Weight Code A(n, d, w)
    with target_codewords = best_known + 1 (from conjecture-bench).

    Args:
        problem_id: ConjectureBench constant-weight-code ID (e.g., 'aebcw-a-27-14-12').
        quota_units: Units to spend (1 unit = 100,000 C++ simulated annealing steps).
        seed: Optional PRNG seed.
    """
    rec = _find_record("brouwer-constant-weight-codes", problem_id)
    if not rec:
        return {"ok": False, "error": f"未找到开放问题 {problem_id}"}

    p = rec["parameters"]
    f = rec["frontier"]
    n, d, w = p["n"], p["d"], p["w"]
    target_codewords = f["best_known"] + 1
    iters = quota_units * CWC_ITERS_PER_UNIT

    ok, quota_info = _consume_quota(
        quota_units,
        f"cwc:{problem_id}",
        f"A({n},{d},{w}) target={target_codewords} words ({iters:,} SA iters)",
    )
    if not ok:
        return {"ok": False, **quota_info}

    actual_seed = seed if seed is not None else int(time.time_ns() & 0xFFFFFFFF)
    proc = subprocess.run(
        [
            str(ENGINE_BIN),
            "cwc",
            str(n),
            str(d),
            str(w),
            str(target_codewords),
            str(iters),
            str(actual_seed),
        ],
        capture_output=True,
        text=True,
        check=True,
    )
    res = json.loads(proc.stdout)
    record_info = _update_frontier_attempt(
        problem_id=problem_id,
        kind="constant_weight_code",
        title=rec["title"],
        metric_name="hamming_violation_energy",
        metric_value=res["best_violation_energy"],
        iterations=res["iterations"],
        solved=res["solved"],
        witness_payload={
            "problem_id": problem_id,
            "parameters": p,
            "frontier": f,
            "target_codewords": target_codewords,
            "best_violation_energy": res["best_violation_energy"],
            "best_conflicting_pairs": res["best_conflicting_pairs"],
            "codewords": res["best_codewords"],
        },
    )
    return {
        "ok": True,
        "problem_id": problem_id,
        "title": rec["title"],
        "published_best_known": f["best_known"],
        "published_upper_bound": f["upper_bound"],
        "target_codewords": target_codewords,
        "batch_best_violation_energy": res["best_violation_energy"],
        "batch_best_conflicting_pairs": res["best_conflicting_pairs"],
        "world_record_broken": res["solved"],
        "iterations": res["iterations"],
        "elapsed_seconds": res["elapsed_seconds"],
        "frontier_status": record_info,
        "quota": quota_info,
    }


@mcp.tool()
def search_ramsey_coloring(
    problem_id: str = "ramsey-r-3-10",
    quota_units: int = 10,
    seed: int | None = None,
) -> dict[str, Any]:
    """
    Spend donated quota units to search for a K_n two-coloring avoiding red K_s and blue K_t
    with n = best_known (proving R(s,t) >= n + 1, beating published record).

    Args:
        problem_id: ConjectureBench Ramsey ID (e.g., 'ramsey-r-3-10' or 'ramsey-r-4-6').
        quota_units: Units to spend (1 unit = 20,000 C++ bitmask clique-delta evaluations).
        seed: Optional PRNG seed.
    """
    rec = _find_record("small-ramsey-numbers", problem_id)
    if not rec:
        return {"ok": False, "error": f"未找到开放问题 {problem_id}"}

    p = rec["parameters"]
    f = rec["frontier"]
    s, t = p["s"], p["t"]
    n = f["best_known"]
    iters = quota_units * RAMSEY_ITERS_PER_UNIT

    ok, quota_info = _consume_quota(
        quota_units,
        f"ramsey:{problem_id}",
        f"R({s},{t}) on K_{n} ({iters:,} edge-flip evals)",
    )
    if not ok:
        return {"ok": False, **quota_info}

    actual_seed = seed if seed is not None else int(time.time_ns() & 0xFFFFFFFF)
    proc = subprocess.run(
        [
            str(ENGINE_BIN),
            "ramsey",
            str(n),
            str(s),
            str(t),
            str(iters),
            str(actual_seed),
        ],
        capture_output=True,
        text=True,
        check=True,
    )
    res = json.loads(proc.stdout)
    record_info = _update_frontier_attempt(
        problem_id=problem_id,
        kind="ramsey_number",
        title=rec["title"],
        metric_name="monochromatic_cliques",
        metric_value=res["best_total_monochromatic_cliques"],
        iterations=res["iterations"],
        solved=res["solved"],
        witness_payload={
            "problem_id": problem_id,
            "parameters": p,
            "frontier": f,
            "target_vertices": n,
            "best_total_monochromatic_cliques": res["best_total_monochromatic_cliques"],
            "best_red_Ks": res["best_red_Ks"],
            "best_blue_Kt": res["best_blue_Kt"],
            "red_adjacency_hex": res["red_adjacency_hex"],
        },
    )
    return {
        "ok": True,
        "problem_id": problem_id,
        "title": rec["title"],
        "published_lower_bound": f["best_known"],
        "published_upper_bound": f["upper_bound"],
        "searching_K_n": n,
        "batch_best_monochromatic_cliques": res["best_total_monochromatic_cliques"],
        "batch_best_red_Ks": res["best_red_Ks"],
        "batch_best_blue_Kt": res["best_blue_Kt"],
        "world_record_broken": res["solved"],
        "iterations": res["iterations"],
        "elapsed_seconds": res["elapsed_seconds"],
        "frontier_status": record_info,
        "quota": quota_info,
    }


@mcp.tool()
def verify_saved_witness(problem_id: str) -> dict[str, Any]:
    """
    Independently verify a saved best witness / near-witness using pure Python
    from scratch (no trust in the C++ search engine).
    """
    if not re.fullmatch(r"[A-Za-z0-9._-]+", problem_id):
        return {"ok": False, "error": "非法的 problem_id"}
    path = WITNESS_DIR / f"{problem_id}.json"
    if not path.exists():
        path = COMMITTED_WITNESS_DIR / f"{problem_id}.json"
    if not path.exists():
        return {"ok": False, "error": f"暂无 {problem_id} 的保存构造"}
    data = json.loads(path.read_text(encoding="utf-8"))

    if "blocks" in data:
        p = data["parameters"]
        v, k, t = p["v"], p["k"], p["t"]
        blocks = [set(b) for b in data["blocks"]]
        assert all(len(b) == k and min(b) >= 1 and max(b) <= v for b in blocks)
        uncovered = []
        for sub in combinations(range(1, v + 1), t):
            s = set(sub)
            if not any(s.issubset(b) for b in blocks):
                uncovered.append(list(sub))
        return {
            "ok": True,
            "problem_id": problem_id,
            "kind": "covering_design",
            "blocks_count": len(blocks),
            "verified_uncovered_count": len(uncovered),
            "sample_uncovered": uncovered[:5],
            "valid_world_record": len(uncovered) == 0,
        }

    if "codewords" in data:
        p = data["parameters"]
        n, d, w = p["n"], p["d"], p["w"]
        words = data["codewords"]
        assert all(len(cw) == n and set(cw) <= {"0", "1"} and cw.count("1") == w for cw in words)
        assert len(set(words)) == len(words), "duplicate codewords"
        bad_pairs = 0
        min_dist = n
        for i in range(len(words)):
            for j in range(i + 1, len(words)):
                dist = sum(c1 != c2 for c1, c2 in zip(words[i], words[j]))
                if dist < min_dist:
                    min_dist = dist
                if dist < d:
                    bad_pairs += 1
        return {
            "ok": True,
            "problem_id": problem_id,
            "kind": "constant_weight_code",
            "codewords_count": len(words),
            "required_min_distance": d,
            "verified_min_distance": min_dist,
            "verified_bad_pairs": bad_pairs,
            "valid_world_record": bad_pairs == 0,
        }

    if "red_adjacency_hex" in data:
        p = data["parameters"]
        s, t = p["s"], p["t"]
        adj = [int(h, 16) for h in data["red_adjacency_hex"]]
        n = len(adj)
        for u in range(n):
            assert 0 <= adj[u] < (1 << n), f"adjacency mask out of bounds at {u}"
            assert ((adj[u] >> u) & 1) == 0, f"self-loop at vertex {u}"
            for v in range(u + 1, n):
                assert ((adj[u] >> v) & 1) == ((adj[v] >> u) & 1), f"asymmetric edge ({u}, {v})"

        def count_k(is_red: bool, k_size: int) -> int:
            masks = adj if is_red else [((1 << n) - 1) ^ (1 << u) ^ adj[u] for u in range(n)]
            total = 0

            def rec_count(cand: int, rem: int) -> int:
                if rem == 0:
                    return 1
                if cand.bit_count() < rem:
                    return 0
                res_c = 0
                m = cand
                while m:
                    lsb = m & -m
                    u = lsb.bit_length() - 1
                    m ^= lsb
                    res_c += rec_count(masks[u] & m, rem - 1)
                return res_c

            total = rec_count((1 << n) - 1, k_size)
            return total

        r_cnt = count_k(True, s)
        b_cnt = count_k(False, t)
        return {
            "ok": True,
            "problem_id": problem_id,
            "kind": "ramsey_number",
            "vertices": n,
            "verified_red_Ks": r_cnt,
            "verified_blue_Kt": b_cnt,
            "valid_world_record": (r_cnt + b_cnt) == 0,
        }

    return {"ok": False, "error": "未知构造格式"}


@mcp.tool()
def get_verification_summary() -> dict[str, Any]:
    """Return cumulative open-frontier search progress and quota ledger."""
    ledger = _load_json(LEDGER_PATH, DEFAULT_LEDGER)
    state = _load_json(FRONTIER_STATE_PATH, DEFAULT_FRONTIER_STATE)
    return {
        "quota_pool": {
            "total_donated": ledger["total_donated"],
            "total_consumed": ledger["total_consumed"],
            "remaining_units": ledger["total_donated"] - ledger["total_consumed"],
            "recent_donations": ledger["donations"][-5:],
            "recent_consumptions": ledger["consumptions"][-5:],
        },
        "open_frontier_progress": state,
    }


if __name__ == "__main__":
    mcp.run(transport="stdio")
