#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source_dir="$PWD"
packages="${1:?Usage: bash verify.sh /path/to/.lake/packages /path/to/contact-provider}"
packages="$(cd "$packages" && pwd)"
contact="$(cd "${2:?Provide the exact contact provider directory}" && pwd)"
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
while IFS=$'	' read -r provider pin path sha module; do
    case "$provider" in
        contact) root="$contact" ;;
        bundled) root="$source_dir" ;;
        *) echo "Unknown provider: $provider" >&2; exit 1 ;;
    esac
    src="$root/$module.lean"
    [[ "$(git hash-object "$src")" == "$sha" ]]
    cp "$src" "$tmp/$module.lean"
    if [[ "$provider" == contact ]]; then
        echo "Checking public provider $module at $pin:$path ($sha)"
    else
        echo "Checking bundled provider $module ($sha)"
    fi
    (cd "$tmp"; "$lean_bin" -j1 -s65536 -o "$module.olean" "$module.lean")
done < PROVIDERS.tsv
cp SloshingPartIJoined.lean "$tmp/"
(cd "$tmp"; "$lean_bin" -j1 -s65536 -o SloshingPartIJoined.olean SloshingPartIJoined.lean)
cp VerifySloshingPartIJoined.lean "$tmp/"
(cd "$tmp"; "$lean_bin" -j1 -s65536 VerifySloshingPartIJoined.lean) | tee "$tmp/verify.log"
tr '\n' ' ' <"$tmp/verify.log" | tr -s ' ' >"$tmp/verify-flat.log"
while read -r theorem; do
    grep -Fq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/verify-flat.log"
done < <(awk '/^#check /{print $2}' VerifySloshingPartIJoined.lean)
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$tmp/verify.log"
