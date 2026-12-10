#!/usr/bin/env bash
set -euo pipefail

# Cloud-only safety guard: only configure in Antigravity remote Linux VM
if [[ ! -d "/home/antigravity" ]] && ! command -v agy-plugin-proxy >/dev/null 2>&1; then
  echo "ERROR: Not in an Antigravity cloud VM environment. Refusing to configure locally." >&2
  exit 1
fi

SKILL_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
APP_DIR="/home/antigravity/math-quota-mcp"
DATA_DIR="$APP_DIR/data"
BENCH_DIR="/home/antigravity/conjecture-bench"
CFG_DIR="/home/antigravity/.gemini/config"
CFG_FILE="$CFG_DIR/mcp_config.json"

PYTHON_BIN="/opt/pyenv/shims/python3"
if [[ ! -x "$PYTHON_BIN" ]]; then
  PYTHON_BIN="$(command -v python3)"
fi

echo "[1/5] Checking Python MCP SDK..."
if ! "$PYTHON_BIN" -c "from mcp.server.mcpserver import MCPServer" 2>/dev/null; then
  pip install --quiet mcp
fi

echo "[2/5] Preparing ConjectureBench dataset..."
if [[ ! -d "$BENCH_DIR" ]]; then
  if command -v gh >/dev/null 2>&1 && gh auth status >/dev/null 2>&1; then
    gh repo clone bespokelabsai/conjecture-bench "$BENCH_DIR" -- --depth=1
  else
    git clone --depth=1 https://github.com/bespokelabsai/conjecture-bench.git "$BENCH_DIR"
  fi
fi

echo "[3/5] Installing & compiling C++ (-O3) frontier search engine..."
mkdir -p "$APP_DIR" "$DATA_DIR/witnesses"
cp "$SKILL_ROOT/scripts/frontier_engine.cpp" "$APP_DIR/frontier_engine.cpp"
cp "$SKILL_ROOT/scripts/server.py" "$APP_DIR/server.py"
g++ -O3 -std=c++20 -march=native -pthread "$APP_DIR/frontier_engine.cpp" -o "$APP_DIR/frontier_engine"

echo "[4/5] Restoring saved frontier checkpoints (if missing)..."
if [[ ! -f "$DATA_DIR/frontier_state.json" ]] && [[ -f "$SKILL_ROOT/references/frontier_state.json" ]]; then
  cp "$SKILL_ROOT/references/frontier_state.json" "$DATA_DIR/frontier_state.json"
fi
if [[ ! -f "$DATA_DIR/ledger.json" ]] && [[ -f "$SKILL_ROOT/references/ledger.json" ]]; then
  cp "$SKILL_ROOT/references/ledger.json" "$DATA_DIR/ledger.json"
fi
if [[ -d "$SKILL_ROOT/references/witnesses" ]]; then
  cp -n "$SKILL_ROOT/references/witnesses/"*.json "$DATA_DIR/witnesses/" 2>/dev/null || true
fi

echo "[5/5] Registering math-quota-verifier in $CFG_FILE..."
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

echo "Cloud MCP setup complete."
