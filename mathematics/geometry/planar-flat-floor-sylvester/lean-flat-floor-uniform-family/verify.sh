#!/usr/bin/env bash
set -euo pipefail
export GIT_OPTIONAL_LOCKS=0
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to the trusted prepared package directory}"
lbin="${LEAN_BIN:-lean}"
base="$(cd -- "${SYLVESTER_BASE:-../lean-flat-floor-quantitative}" && pwd)"
manifest="$base/lake-manifest.json"
[[ "$("$lbin" --short-version)" == 4.24.0 ]]
[[ "$("$lbin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
sha_check() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
}
check_inputs() {
  sha_check
  [[ "$(git hash-object -- "$base/SHA256SUMS")" == 4d3ab6a031550b4741a2a8ba3e6c1c2a5aeffc43 ]]
  [[ "$(git hash-object -- "$manifest")" == 758c2d918403321205e13f8333d3c89b86df4983 ]]
  [[ "$(git hash-object -- "$base/lean-toolchain")" == c00a53503cc3cc776c290056ed21ce7e5d80b083 ]]
  (cd "$base"; sha_check)
  python3 - "$manifest" "$LEAN_PACKAGES" <<'PY'
import json, os, subprocess, sys
packages = json.load(open(sys.argv[1]))["packages"]
if len(packages) != 9:
    raise SystemExit("Expected nine locked dependencies")
for p in packages:
    d = os.path.join(sys.argv[2], p["name"])
    rev = subprocess.check_output(["git", "-C", d, "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", d, "status", "--porcelain", "--untracked-files=no"], text=True)
    if rev != p["rev"] or dirty:
        raise SystemExit("Unexpected dependency revision or tracked changes: " + p["name"])
PY
}
check_inputs
deps="$(python3 - "$manifest" "$LEAN_PACKAGES" <<'PY'
import json, os, sys
paths = [os.path.abspath(os.path.join(sys.argv[2], p["name"], ".lake", "build", "lib", "lean"))
         for p in json.load(open(sys.argv[1]))["packages"]]
if not os.path.isdir(os.path.join(sys.argv[2], "mathlib", ".lake", "build", "lib", "lean")):
    raise SystemExit("Prepared Mathlib output directory missing")
print(os.pathsep.join(p for p in paths if os.path.isdir(p)))
PY
)"
if [[ -n "${SYLVESTER_BASE_OLEANS:-}" ]]; then
  prior="$(cd -- "$SYLVESTER_BASE_OLEANS" && pwd)"
  export LEAN_PATH="$out:$prior:$deps"
else
  export LEAN_PATH="$out:$deps"
  base_check() { (cd "$base"; "$lbin" -j1 -s65536 -o "$out/$1.olean" "$1.lean"); }
  for m in SylvesterGeometry SylvesterGrid SylvesterBoxes SylvesterMeasure SylvesterWitnessBase SylvesterOrderBase SylvesterFloor SylvesterFullEvent SylvesterPentagonIdentity SylvesterFastCheck SylvesterQuantRuns SylvesterQuantBridge; do
    base_check "$m"
  done
  for i in $(seq 0 24); do base_check "$(printf 'SylvesterQuantR%02d' "$i")"; done
  base_check SylvesterQuantCount
fi
for m in FamilyPentagon FamilyNormalize FamilyBoxes FamilyTheorem; do
  "$lbin" -j1 -s65536 -o "$out/$m.olean" "$m.lean"
done
"$lbin" -j1 -s65536 VerifySylvesterFamily.lean | tee "$out/audit.txt"
python3 - "$out/audit.txt" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
for n in ("all_small_floor_pentagons", "uniform_raw_bound", "rawEvent_measurable", "push_iid"):
    key = "SylvesterFamily." + n
    a = re.findall(re.escape("'" + key + "' depends on axioms:") + r"\s*\[([^\]]*)\]", s)
    if len(a) != 1 or [x.strip() for x in a[0].split(",")] != ["propext", "Classical.choice", "Quot.sound"]:
        raise SystemExit("Unexpected named axiom report: " + key)
if "sorryAx" in s:
    raise SystemExit("Unexpected sorryAx")
PY
check_inputs
