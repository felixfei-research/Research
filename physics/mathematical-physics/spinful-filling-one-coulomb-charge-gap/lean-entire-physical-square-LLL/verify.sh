#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
kit="$PWD"
pkgs="$(cd "${1:?Usage: bash verify.sh /path/to/.lake/packages /path/to/public/Research}" && pwd)"
official="$(cd "${2:?Public Research source repository required}" && pwd)"
bin="${LEAN_BIN:-lean}"
anchor=7cfe7a37075d4eac08b7ede60eb88d0e4adc5476
[[ "$("$bin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
python3 - "$pkgs" <<'PY'
import json, pathlib, subprocess, sys
p = pathlib.Path(sys.argv[1])
for pkg in json.load(open('lake-manifest.json'))['packages']:
    d = p / pkg['name']
    if pkg['name'] == 'Cli' and not d.exists():
        continue
    assert subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()==pkg['rev']
PY
if command -v sha256sum >/dev/null 2>&1; then sha256sum --quiet -c SHA256SUMS; else shasum -a 256 -s -c SHA256SUMS; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
paths=()
for p in "$pkgs"/*; do
  lib="$p/.lake/build/lib/lean"
  [[ ! -d "$lib" ]] || paths+=("$lib")
done
export LEAN_PATH="$tmp:$(IFS=:; printf '%s' "${paths[*]}")"
while IFS=$'\t' read -r module blob file; do
  [[ "$(git -C "$official" rev-parse "$anchor:$file")" == "$blob" ]]
  git -C "$official" show "$anchor:$file" > "$tmp/$module.lean"
  [[ "$(git hash-object "$tmp/$module.lean")" == "$blob" ]]
  (cd "$tmp"; "$bin" -j1 -s65536 -o "$module.olean" "$module.lean")
done < PROVIDERS.tsv
while read -r module; do
  cp "$kit/$module.lean" "$tmp/$module.lean"
  (cd "$tmp"; "$bin" -j1 -s65536 -o "$module.olean" "$module.lean")
done < MODULES.txt
cp VerifyWholePhysicalLLL.lean "$tmp"
(cd "$tmp"; "$bin" -j1 -s65536 VerifyWholePhysicalLLL.lean) | tee "$tmp/audit.log"
tr '\n' ' ' <"$tmp/audit.log" | tr -s ' ' >"$tmp/audit-flat.log"
while read -r t; do
  grep -Fq "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/audit-flat.log"
done < <(awk '/^#check /{print $2}' VerifyWholePhysicalLLL.lean)
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$tmp/audit.log"
