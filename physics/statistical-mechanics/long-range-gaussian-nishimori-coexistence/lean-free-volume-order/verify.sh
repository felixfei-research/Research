#!/usr/bin/env bash
set -euo pipefail
export GIT_OPTIONAL_LOCKS=0
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
: "${LEAN_PACKAGES:?Set LEAN_PACKAGES to the exact prepared package directory}"
lbin="${LEAN_BIN:-lean}"
base="$(cd -- "${NISHIMORI_BASE:-../lean}" && pwd)"
manifest="$base/lake-manifest.json"
[[ "$("$lbin" --short-version)" == 4.24.0 ]]
[[ "$("$lbin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
check_inputs() {
  if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
  [[ "$(git hash-object -- "$base/NishimoriMerge.lean")" == 3141f8ac72bb9c34f6189de865923c8c4e91f8ab ]]
  [[ "$(git hash-object -- "$base/lake-manifest.json")" == cfb83b8615ad4abfe193a13dde8f8ce268c5adff ]]
  [[ "$(git hash-object -- "$base/lean-toolchain")" == c00a53503cc3cc776c290056ed21ce7e5d80b083 ]]
  python3 - "$manifest" "$LEAN_PACKAGES" <<'PY'
import json, os, subprocess, sys
packages = json.load(open(sys.argv[1]))["packages"]
if len(packages) != 9:
    raise SystemExit("Expected nine locked dependencies")
for p in packages:
    path = os.path.join(sys.argv[2], p["name"])
    revision = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    status = subprocess.check_output(["git", "-C", path, "status", "--porcelain", "--untracked-files=no"], text=True)
    if revision != p["rev"] or status:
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
export LEAN_PATH="$out:$deps"
cp -- "$base/NishimoriMerge.lean" "$out/"
(cd "$out"; "$lbin" -j1 -s65536 -o "$out/NishimoriMerge.olean" NishimoriMerge.lean)
for m in NashPlant NashProduct NashAveraging NashScales NashGaussianTail NashCross NashConditional NashGraph NashEstimator NashBad NashStep NashBudget NashBlockLaw NashEvent NashRound NashInduct NashTransfer NashPartial NashVolume NashPad NashAllVolume NashPhysical NashTheorem; do
  "$lbin" -j1 -s65536 -o "$out/$m.olean" "$m.lean"
done
"$lbin" -j1 -s65536 VerifyNishimoriOrder.lean | tee "$out/audit.txt"
python3 - "$out/audit.txt" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
for n in ("nishimori_free_volume_order", "physical_average_eq", "actual_volume_overlap",
          "actual_block_failure", "actual_overlap_transfer"):
    key = "NishimoriOrder." + n
    a = re.findall(re.escape("'" + key + "' depends on axioms:") + r"\s*\[([^\]]*)\]", s)
    if len(a) != 1 or [x.strip() for x in a[0].split(",")] != ["propext", "Classical.choice", "Quot.sound"]:
        raise SystemExit("Unexpected named axiom report: " + key)
if "sorryAx" in s:
    raise SystemExit("Unexpected sorryAx")
PY
check_inputs
