#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
deps="$(cd "${1:?Supply prepared .lake/packages}" && pwd)"
LEAN_BIN="${LEAN_BIN:-lean}"
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
shasum -a 256 -c SHA256SUMS
check_deps() {
  python3 - "$deps" <<'PY'
import json, pathlib, subprocess, sys
pkgs = json.load(open("lake-manifest.json"))["packages"]
assert len(pkgs) == 9
for p in pkgs:
    d = pathlib.Path(sys.argv[1]) / p["name"]
    def git(*args):
        return subprocess.check_output(["git", "-C", str(d), *args], text=True).strip()
    assert git("rev-parse", "HEAD") == p["rev"], p["name"]
    assert not git("status", "--porcelain", "--untracked-files=no"), p["name"]
PY
}
check_deps
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out$(for d in "$deps"/*; do printf ':%s' "$d/.lake/build/lib/lean"; done)"
for mod in FringeCycle FringeQueue FringeDescent FringeWeights FringeProduct FringeRotation FringeOrbit FringeFinSplit FringeConditioning FringeBlocks FringeNormalization FringeAggregate FringeStacks FringeEndpoint; do
  "$LEAN_BIN" -j1 -s65536 -o "$out/$mod.olean" "$mod.lean"
done
"$LEAN_BIN" -j1 -s65536 VerifyGWFringe.lean | tee "$out/audit"
test "$(grep -F 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/audit" | wc -l | tr -d ' ')" = 6
shasum -a 256 -c SHA256SUMS
check_deps
