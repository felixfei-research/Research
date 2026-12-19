#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source_dir="$PWD"
packages="${1:?Usage: bash verify.sh /path/to/.lake/packages [manuscript directory]}"
paper="${2:-..}"
packages="$(cd "$packages" && pwd)"
paper="$(cd "$paper" && pwd)"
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
while IFS=$'\t' read -r git_hash relative; do
    file="$(basename "$relative")"
    [[ "$(git hash-object "$paper/$relative")" == "$git_hash" ]]
    cp "$paper/$relative" "$tmp/$file"
    (cd "$tmp"; "$lean_bin" -j1 -s65536 -o "${file%.lean}.olean" "$file")
done < PUBLIC-DEPENDENCIES.tsv
while read -r module; do
    cp "$source_dir/$module.lean" "$tmp/$module.lean"
    (cd "$tmp"; "$lean_bin" -j1 -s65536 -o "$module.olean" "$module.lean")
done < MODULES.txt
cp VerifyQuantumDotStrictDirac.lean "$tmp/"
(cd "$tmp"; "$lean_bin" -j1 -s65536 VerifyQuantumDotStrictDirac.lean) | tee "$tmp/verify.log"
tr '\n' ' ' <"$tmp/verify.log" | tr -s ' ' >"$tmp/verify-flat.log"
while read -r theorem; do
    grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/verify-flat.log"
done < <(awk '/^#check /{print $2}' VerifyQuantumDotStrictDirac.lean)
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$tmp/verify.log"
