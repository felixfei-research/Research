#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
deps="$(cd "${1:?Supply prepared official .lake/packages}" && pwd -P)"
LEAN_BIN="${LEAN_BIN:-lean}"
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
shasum -a 256 -c SHA256SUMS
check_deps() {
  python3 - "$deps" <<'PY2'
import json, pathlib, subprocess, sys
pkgs = json.load(open("lake-manifest.json"))["packages"]
assert len(pkgs) == 9
for p in pkgs:
    d = pathlib.Path(sys.argv[1]) / p["name"]
    def git(*args):
        return subprocess.check_output(["git", "-C", str(d), *args], text=True).strip()
    assert git("rev-parse", "HEAD") == p["rev"], p["name"]
    assert not git("status", "--porcelain", "--untracked-files=no"), p["name"]
PY2
}
check_deps
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out$(for d in "$deps"/*; do printf ':%s' "$d/.lake/build/lib/lean"; done)"
test "$(wc -l < BUILD-ORDER.txt | tr -d ' ')" = 18
while IFS= read -r mod; do
  "$LEAN_BIN" -j1 -s65536 -o "$out/$mod.olean" "$mod.lean"
done < BUILD-ORDER.txt
"$LEAN_BIN" -j1 -s65536 VerifyCircumradius.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY2'
import pathlib, re, sys
t = pathlib.Path(sys.argv[1]).read_text()
a = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", t))
expected = {"TruncatedCircumradius.spectral_principal_equals_circumradius", "TruncatedCircumradius.largestHessian_eigenpair", "TruncatedCircumradius.eigenvalue_le_largestHessian"}
assert set(a) == expected, a
for k in expected:
    assert [s.strip() for s in a[k].split(",")] == ["propext", "Classical.choice", "Quot.sound"], a
PY2
shasum -a 256 -c SHA256SUMS
check_deps
