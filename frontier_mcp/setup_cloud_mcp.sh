#!/usr/bin/env bash
set -euo pipefail

# Cloud-only safety guard: only configure in Antigravity remote Linux VM
if [[ ! -d "/home/antigravity" ]] && ! command -v agy-plugin-proxy >/dev/null 2>&1; then
  echo "ERROR: Not in an Antigravity cloud VM environment. Refusing to configure locally." >&2
  exit 1
fi

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
APP_DIR="/home/antigravity/math-quota-mcp"
DATA_DIR="$APP_DIR/data"
PROOF_DIR="$APP_DIR/exact_c18_11_3_proof"
BENCH_DIR="/home/antigravity/conjecture-bench"
CFG_DIR="/home/antigravity/.gemini/config"
CFG_FILE="$CFG_DIR/mcp_config.json"

resolve_src() {
  for cand in "$@"; do
    if [[ -e "$cand" ]]; then
      echo "$cand"
      return 0
    fi
  done
  return 1
}

PYTHON_BIN="/opt/pyenv/shims/python3"
if [[ ! -x "$PYTHON_BIN" ]]; then
  PYTHON_BIN="$(command -v python3)"
fi

echo "[1/7] Checking Python MCP SDK & PySAT (CaDiCaL + RC2 MaxSAT)..."
if ! "$PYTHON_BIN" -c "from mcp.server.mcpserver import MCPServer" 2>/dev/null; then
  pip install --quiet mcp
fi
if ! "$PYTHON_BIN" -c "from pysat.solvers import Cadical195; from pysat.examples.rc2 import RC2" 2>/dev/null; then
  pip install --quiet python-sat
fi

echo "[2/7] Preparing ConjectureBench dataset..."
if [[ ! -d "$BENCH_DIR" ]]; then
  if command -v gh >/dev/null 2>&1 && gh auth status >/dev/null 2>&1; then
    gh repo clone bespokelabsai/conjecture-bench "$BENCH_DIR" -- --depth=1
  else
    git clone --depth=1 https://github.com/bespokelabsai/conjecture-bench.git "$BENCH_DIR"
  fi
fi

echo "[3/7] Installing & compiling C++20 (-O3 -pthread) frontier search engine..."
mkdir -p "$APP_DIR" "$DATA_DIR/witnesses" "$PROOF_DIR"
ENGINE_SRC="$(resolve_src "$REPO_ROOT/frontier_mcp/frontier_engine.cpp" "$REPO_ROOT/scripts/frontier_engine.cpp")"
SERVER_SRC="$(resolve_src "$REPO_ROOT/frontier_mcp/server.py" "$REPO_ROOT/scripts/server.py")"
cp "$ENGINE_SRC" "$APP_DIR/frontier_engine.cpp"
cp "$SERVER_SRC" "$APP_DIR/server.py"
g++ -O3 -std=c++20 -march=native -pthread "$APP_DIR/frontier_engine.cpp" -o "$APP_DIR/frontier_engine"

echo "[4/7] Restoring saved frontier checkpoints & C(18,11,3)=10 proof suite..."
if [[ ! -f "$DATA_DIR/frontier_state.json" ]] && [[ -f "$REPO_ROOT/references/frontier_state.json" ]]; then
  cp "$REPO_ROOT/references/frontier_state.json" "$DATA_DIR/frontier_state.json"
fi
if [[ ! -f "$DATA_DIR/ledger.json" ]] && [[ -f "$REPO_ROOT/references/ledger.json" ]]; then
  cp "$REPO_ROOT/references/ledger.json" "$DATA_DIR/ledger.json"
fi
if WITNESS_SRC="$(resolve_src "$REPO_ROOT/frontier_mcp/witnesses" "$REPO_ROOT/references/witnesses")"; then
  cp -n "$WITNESS_SRC/"*.json "$DATA_DIR/witnesses/" 2>/dev/null || true
fi
for f in enum_top5.cpp prove_and_verify_c18_11_3.py; do
  if SRC="$(resolve_src "$REPO_ROOT/proof_c18_11_3/$f" "$REPO_ROOT/scripts/$f")" && [[ ! -f "$PROOF_DIR/$f" ]]; then
    cp "$SRC" "$PROOF_DIR/$f"
  fi
done
if SRC="$(resolve_src "$REPO_ROOT/proof_c18_11_3/top5_orbits.txt" "$REPO_ROOT/references/top5_orbits.txt")" && [[ ! -f "$PROOF_DIR/top5_orbits.txt" ]]; then
  cp "$SRC" "$PROOF_DIR/top5_orbits.txt"
fi
if SRC="$(resolve_src "$REPO_ROOT/proof_c18_11_3/certificate_summary.json" "$REPO_ROOT/references/c18_11_3_drat_certificate.json")" && [[ ! -f "$PROOF_DIR/certificate_summary.json" ]]; then
  cp "$SRC" "$PROOF_DIR/certificate_summary.json"
fi

echo "[5/7] Checking CaDiCaL CLI & drat-trim SAT proof verifier..."
if ! command -v cadical >/dev/null 2>&1; then
  sudo apt-get update -qq && sudo apt-get install -y -qq cadical
fi
if [[ ! -x "/tmp/drat-trim/drat-trim" ]] && ! command -v drat-trim >/dev/null 2>&1; then
  git clone --depth=1 https://github.com/marijnheule/drat-trim.git /tmp/drat-trim
  gcc -O3 /tmp/drat-trim/drat-trim.c -o /tmp/drat-trim/drat-trim
fi

echo "[6/7] Checking Lean 4 & Lake (elan stable toolchain)..."
export PATH="$HOME/.elan/bin:$PATH"
if ! command -v lean >/dev/null 2>&1; then
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain stable
  if ! grep -q '.elan/bin' "$HOME/.bashrc" 2>/dev/null; then
    echo 'export PATH="$HOME/.elan/bin:$PATH"' >> "$HOME/.bashrc"
  fi
fi
lean --version
lake --version

echo "[7/7] Registering math-quota-verifier in $CFG_FILE..."
mkdir -p "$CFG_DIR"
"$PYTHON_BIN" - "$CFG_FILE" "$PYTHON_BIN" "$APP_DIR/server.py" <<'PY'
import json, sys
from pathlib import Path

cfg_path = Path(sys.argv[1])
py_bin = sys.argv[2]
srv_path = sys.argv[3]

if cfg_path.exists():
    data = json.loads(cfg_path.read_text(encoding="utf-8"))
else:
    data = {}
data.setdefault("mcpServers", {})
data["mcpServers"]["math-quota-verifier"] = {
    "command": py_bin,
    "args": [srv_path],
}
cfg_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
PY

echo "Cloud MCP + SAT/DRAT + Lean 4 setup complete."
