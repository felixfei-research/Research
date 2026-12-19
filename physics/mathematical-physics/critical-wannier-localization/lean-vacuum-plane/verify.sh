#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_BIN:?}" "${MATHLIB_PACKAGES:?}"
[ "$("$LEAN_BIN" --short-version)" = 4.24.0 ]
[ "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]
python3 - "$MATHLIB_PACKAGES" <<'PY'
import json,pathlib,subprocess,sys
root=pathlib.Path(sys.argv[1])
for pkg in json.load(open('lake-manifest.json'))['packages']:
    if pkg.get('type') == 'git':
        repo = str(root/pkg['name'])
        rev = subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()
        if rev != pkg['rev']:
            raise SystemExit(f"Unexpected revision for {pkg['name']}")
        tracked = subprocess.check_output(
            ['git','-C',repo,'status','--porcelain','--untracked-files=no'],text=True)
        if tracked:
            raise SystemExit(f"Modified tracked dependency files: {pkg['name']}")
PY
shasum -a 256 -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp:$(find -L "$MATHLIB_PACKAGES" -type d -path '*/build/lib/lean' | paste -sd: -)"
for part in Stack Shift Plane Local Main; do
  f="Vacancy$part"
  "$LEAN_BIN" -j1 -s65536 -o "$tmp/$f.olean" "$f.lean" >"$tmp/$f.log" 2>&1 || { cat "$tmp/$f.log"; exit 1; }
  if grep -E 'sorryAx|uses .sorry.' "$tmp/$f.log"; then exit 1; fi
done
grep -Fx "'WannierVacuum.actual_wannier_vacuum_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/VacancyMain.log"
