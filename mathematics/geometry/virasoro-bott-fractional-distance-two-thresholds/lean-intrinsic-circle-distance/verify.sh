#!/usr/bin/env bash
# Usage: LEAN_BIN=/.../lean bash verify.sh VIRASORO-PAPER-DIR /.../.lake/packages
set -euo pipefail
upstream="$(cd "${1:?pass the official Virasoro paper checkout directory}" && pwd -P)"
packages="$(cd "${2:?pass the prepared official .lake/packages directory}" && pwd -P)"
script_dir="$(cd "$(dirname "$0")" && pwd -P)"
cd "$script_dir"
lbin="${LEAN_BIN:-lean}"
[[ "$("$lbin" --short-version)" == 4.24.0 ]]
[[ "$("$lbin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
check_inputs() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c SHA256SUMS
  else
    shasum -a 256 -c SHA256SUMS
  fi
  while IFS=$'\t' read -r hash file; do
    [[ "$(git hash-object -- "$upstream/$file")" == "$hash" ]]
  done < UPSTREAM.tsv
  python3 - "$upstream/lean-critical-center/lake-manifest.json" "$packages" <<'PY'
import json, os, subprocess, sys
pins = json.load(open(sys.argv[1]))["packages"]
assert len(pins) == 9 and len({p["name"] for p in pins}) == 9
for p in pins:
    d = os.path.join(sys.argv[2], p["name"])
    assert subprocess.check_output(["git","-C",d,"rev-parse","HEAD"], text=True).strip() == p["rev"], p["name"]
    assert not subprocess.check_output(["git","-C",d,"status","--porcelain","--untracked-files=no"], text=True), p["name"]
PY
}
check_inputs
deps="$(python3 - "$upstream/lean-critical-center/lake-manifest.json" "$packages" <<'PY'
import json, os, sys
assert os.path.isdir(os.path.join(sys.argv[2],"mathlib",".lake","build","lib","lean"))
paths=[os.path.join(sys.argv[2],p["name"],".lake","build","lib","lean") for p in json.load(open(sys.argv[1]))["packages"]]
print(os.pathsep.join(x for x in paths if os.path.isdir(x)))
PY
)"
export LEAN_PATH="$out:$deps"
while IFS=$'\t' read -r hash file; do
  case "$file" in
    *.lean)
      name="$(basename "$file")"
      cp -- "$upstream/$file" "$out/$name"
      (cd "$out"; "$lbin" -j1 -s65536 -o "${name%.lean}.olean" "$name")
      ;;
  esac
done < UPSTREAM.tsv
while IFS= read -r name; do
  "$lbin" -j1 -s65536 -o "$out/$name.olean" "$name.lean"
done < replay-order.txt
"$lbin" -j1 -s65536 VerifyIntrinsicCircle.lean | tee "$out/audit.txt"
python3 - "$out/audit.txt" <<'PY'
import re, sys
text=open(sys.argv[1]).read()
assert "sorryAx" not in text
for name in ("actual_embedded_circle_bott_distance", "intrinsic_base_infimum", "intrinsic_bott_infimum", "bott_eq_of_actual_circle_eq"):
    token = "'VirasoroCircleLift." + name + "' depends on axioms:"
    matches = re.findall(re.escape(token) + r"\s*\[([^\]]*)\]", text)
    assert len(matches) == 1 and [s.strip() for s in matches[0].split(",")] == ["propext","Classical.choice","Quot.sound"], token
PY
check_inputs
