#!/usr/bin/env bash
set -euo pipefail
ROOT="${GOLDBACH_ROOT:-$HOME/goldbach}"
mkdir -p "$ROOT"
echo "[1/4] elan + Lean 4.36.0"
if [ ! -x "$HOME/.elan/bin/elan" ]; then curl -fsSL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y; fi
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install leanprover/lean4:v4.36.0
echo "[2/4] goldbach-proofs clone"
[ -d "$ROOT/goldbach-proofs" ] || git -c core.autocrlf=false -c core.eol=lf clone --depth 1 https://github.com/CGandGameEngineLearner/goldbach-proofs.git "$ROOT/goldbach-proofs"
echo "[3/4] Mathlib cache (about 8 GB)"
(cd "$ROOT/goldbach-proofs/lean" && lake exe cache get)
echo "[4/4] python deps + certificates"
python3 -m pip install --user zstandard scipy
[ -d "$ROOT/sq17-rational-certificate" ] || git clone https://github.com/wufangsihan-bit/sq17-rational-certificate.git "$ROOT/sq17-rational-certificate"
(cd "$ROOT/sq17-rational-certificate" && python3 audit.py --sample 40 --replay)
echo "done: $ROOT"
