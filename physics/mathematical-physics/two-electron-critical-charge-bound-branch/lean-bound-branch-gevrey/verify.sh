#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source_dir="$PWD"
provider="${2:-../lean}"
provider="$(cd "$provider" && pwd)"
[[ "$(git hash-object "$provider/QuasimodeResidual.lean")" == 37844bb488e65d95392430eca320850b85fc4f4e ]]
[[ "$(shasum -a 256 "$provider/lake-manifest.json" | awk '{print $1}')" == a6ff827c0783aa3373fde944ef219ac8514a05f77a36f11d98e74374a0fa0ea7 ]]
[[ "$(cat "$provider/lean-toolchain")" == leanprover/lean4:v4.24.0 ]]
packages="${1:?Usage: bash verify.sh /path/to/.lake/packages}"
packages="$(cd "$packages" && pwd)"
lean_bin="${LEAN_BIN:-lean}"
[[ "$("$lean_bin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git -C "$packages/mathlib" rev-parse HEAD)" == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
python3 - "$packages" "$provider/lake-manifest.json" <<'PY'
import json
import pathlib
import subprocess
import sys
root = pathlib.Path(sys.argv[1])
for package in json.load(open(sys.argv[2]))["packages"]:
    path = root / package["name"]
    if package["name"] == "Cli" and not path.exists():
        continue
    actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    assert actual == package["rev"], (path, actual, package["rev"])
PY
if command -v sha256sum >/dev/null 2>&1; then sha256sum --quiet -c SHA256SUMS; else shasum -a 256 -s -c SHA256SUMS; fi
paths=()
for pkg in "$packages"/*; do
    lib="$pkg/.lake/build/lib/lean"
    if [ -d "$lib" ]; then paths+=("$lib"); fi
done
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
resolved="$(IFS=:; echo "${paths[*]}")"
export LEAN_PATH="$tmp:$resolved"
cp "$provider/QuasimodeResidual.lean" "$tmp/"
(cd "$tmp"; "$lean_bin" -j1 -s65536 -o QuasimodeResidual.olean QuasimodeResidual.lean)
while read -r module; do
    cp "$source_dir/$module.lean" "$tmp/$module.lean"
    (cd "$tmp"; "$lean_bin" -j1 -s65536 -o "$module.olean" "$module.lean")
done < MODULES.txt
cp VerifyChargeGevrey.lean "$tmp/"
(cd "$tmp"; "$lean_bin" -j1 -s65536 VerifyChargeGevrey.lean)
