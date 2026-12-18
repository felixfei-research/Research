#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
if [ "$#" -ne 2 ]; then echo "Usage: ${0##*/} OFFICIAL_RESEARCH_CHECKOUT PREPARED_LAKE_PACKAGES" >&2; exit 2; fi
repo=$(cd "$1" && pwd -P)
packages=$(cd "$2" && pwd -P)
lean=${LEAN_BIN:-lean}
[ "$("$lean" --githash)" = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" ]
pin=914e6a6878e47460bd2c8da2ba23313ebc92aeee
git -C "$repo" cat-file -e "$pin^{commit}"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/new" "$scratch/upstream"
dep_paths=""
while IFS=$'\t' read -r name rev; do
  dep="$packages/$name"
  [ "$(git -C "$dep" rev-parse HEAD)" = "$rev" ]
  [ -z "$(git -C "$dep" status --porcelain --untracked-files=no)" ]
  if [ -d "$dep/.lake/build/lib/lean" ]; then
    dep_paths="${dep_paths:+$dep_paths:}$dep/.lake/build/lib/lean"
  fi
done < "$here/DEPENDENCIES.tsv"
[ -n "$dep_paths" ]
[ -d "$packages/mathlib/.lake/build/lib/lean/Mathlib" ]
if [ -z "${NASH_VERIFIED_BASELINE_PATH:-}" ] && [ "${NASH_REBUILD_BASELINE:-0}" != 1 ]; then
  echo "Set NASH_VERIFIED_BASELINE_PATH to independently built pinned predecessors; for a one-time rebuild set NASH_REBUILD_BASELINE=1." >&2
  exit 2
fi
python3 - "$here" <<'PY'
import hashlib,pathlib,re,sys
p=pathlib.Path(sys.argv[1])
for line in (p/'SOURCE-SHA256.tsv').read_text().splitlines():
    h,n=line.split('\t')
    assert re.fullmatch(r'[A-Za-z0-9_-]+(?:\.[A-Za-z0-9]+)+',n)
    assert hashlib.sha256((p/n).read_bytes()).hexdigest()==h,n
PY
export LEAN_PATH="$scratch/new:$scratch/upstream:${NASH_VERIFIED_BASELINE_PATH:+$NASH_VERIFIED_BASELINE_PATH:}$dep_paths"
while IFS=$'\t' read -r module blob name; do
  [ "$(git -C "$repo" rev-parse "$pin:$name")" = "$blob" ]
  if [ -z "${NASH_VERIFIED_BASELINE_PATH:-}" ]; then
    git -C "$repo" show "$pin:$name" > "$scratch/upstream/$module.lean"
    "$lean" -j1 -o "$scratch/upstream/$module.olean" "$scratch/upstream/$module.lean"
  else
    matched=0
    IFS=: read -r -a dirs <<< "$NASH_VERIFIED_BASELINE_PATH"
    for dir in "${dirs[@]}"; do
      if [ -s "$dir/$module.olean" ] && [ -r "$dir/$module.lean" ]; then
        [ "$(git hash-object "$dir/$module.lean")" = "$blob" ]
        matched=1
        break
      fi
    done
    [ "$matched" -eq 1 ] || { echo "Missing audited upstream module $module" >&2; exit 1; }
  fi
done < "$here/UPSTREAM.tsv"
while IFS= read -r module; do
  cp "$here/$module.lean" "$scratch/new/$module.lean"
  "$lean" -j1 -o "$scratch/new/$module.olean" "$scratch/new/$module.lean"
done < "$here/MODULES.txt"
"$lean" -j1 "$here/VerifyNashCoexistence.lean" | tee "$scratch/audit.log"
python3 - "$scratch/audit.log" <<'PY'
import pathlib,re,sys
s=pathlib.Path(sys.argv[1]).read_text()
assert 'sorryAx' not in s
for name in ('actual_disorder_shift_zero_one', 'actual_quenched_exterior_measure', 'nishimori_quenched_coexistence'):
    pat=rf"'NishimoriCoexistence\.{name}' depends on axioms:\s*\[([^\]]+)\]"
    ax=re.findall(pat,s)
    assert len(ax)==1,(name,ax)
    assert set(re.split(r',\s*',ax[0]))=={'propext','Classical.choice','Quot.sound'},(name,ax)
PY
