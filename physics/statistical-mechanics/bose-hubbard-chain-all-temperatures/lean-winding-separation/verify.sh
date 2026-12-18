#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source_dir="$PWD"
packages="${1:?Usage: bash verify.sh /path/to/.lake/packages [manuscript directory]}"
paper="${2:-..}"
packages="$(cd "$packages" && pwd)"
paper="$(cd "$paper" && pwd)"
provider="$paper/lean/WindingTilt.lean"
[[ "$(git hash-object "$provider")" == 0118dc61dcadf382842d9f8f213116a5fcc0fe66 ]]
for name in lake-manifest.json lean-toolchain; do
    cmp "$source_dir/$name" "$paper/lean/$name"
done
lean_bin="${LEAN_BIN:-lean}"
[[ "$("$lean_bin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
[[ "$(git -C "$packages/mathlib" rev-parse HEAD)" == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
python3 - "$packages" "$source_dir/lake-manifest.json" <<'PY'
import json
import pathlib
import subprocess
import sys
root = pathlib.Path(sys.argv[1])
for package in json.load(open(sys.argv[2]))["packages"]:
    path = root / package["name"]
    # Lake's lean4 CLI package is not imported by this direct Lean replay.
    if package["name"] == "Cli" and not path.exists():
        continue
    actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    assert actual == package["rev"], (path, actual, package["rev"])
PY
paths=()
for pkg in "$packages"/*; do
    lib="$pkg/.lake/build/lib/lean"
    if [ -d "$lib" ]; then paths+=("$lib"); fi
done
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
resolved="$(IFS=:; echo "${paths[*]}")"
export LEAN_PATH="$tmp:$resolved"
cp "$provider" "$tmp/WindingTilt.lean"
for source in BoseWindingMatrix BoseWindingScalar BoseWindingTrace BoseWindingPerron BoseWindingGap VerifyBoseWinding; do
    cp "$source_dir/$source.lean" "$tmp/$source.lean"
done
cd "$tmp"
for module in WindingTilt BoseWindingMatrix BoseWindingScalar BoseWindingTrace BoseWindingPerron BoseWindingGap; do
    "$lean_bin" -j1 -s65536 -o "$module.olean" "$module.lean"
done
"$lean_bin" -j1 -s65536 VerifyBoseWinding.lean
