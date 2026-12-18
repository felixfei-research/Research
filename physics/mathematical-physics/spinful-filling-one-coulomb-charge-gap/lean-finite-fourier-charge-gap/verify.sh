#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
deps="$(cd "${1:?Supply prepared official .lake/packages}" && pwd -P)"
public="$(cd "${2:?Supply authenticated official Research checkout containing provider commit}" && pwd -P)"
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
while IFS=$'\t' read -r pin path sha; do
  base="${path##*/}"
  test "$(git -C "$public" rev-parse "$pin:$path")" = "$sha"
  git -C "$public" show "$pin:$path" >"$out/$base"
  test "$(git hash-object "$out/$base")" = "$sha"
done < PUBLIC-DEPENDENCIES.tsv
export LEAN_PATH="$out$(for d in "$deps"/*; do printf ':%s' "$d/.lake/build/lib/lean"; done)"
for mod in GinibreWall IntegerOccupation; do
  (cd "$out"; "$LEAN_BIN" -j1 -s65536 -o "$mod.olean" "$mod.lean")
done
test "$(wc -l < BUILD-ORDER.txt | tr -d ' ')" = 85
while IFS= read -r mod; do
  "$LEAN_BIN" -j1 -s65536 -o "$out/$mod.olean" "$mod.lean"
done < BUILD-ORDER.txt
"$LEAN_BIN" -j1 -s65536 VerifyLLL.lean | tee "$out/audit"
python3 - "$out/audit" <<'PY2'
import pathlib, re, sys
t = pathlib.Path(sys.argv[1]).read_text()
a = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", t))
expected = {"LLLCharge.actual_LLL_charge_activation", "LLLCharge.actual_projected_LLL_ground_gap", "LLLCharge.normalized_polarized_ground", "LLLCharge.actual_physical_pair_decomposition", "LLLCharge.actual_explicit_projected_pair_ground_gap"}
assert set(a) == expected, a
for k in expected:
    assert [s.strip() for s in a[k].split(",")] == ["propext", "Classical.choice", "Quot.sound"], a
PY2
shasum -a 256 -c SHA256SUMS
check_deps
