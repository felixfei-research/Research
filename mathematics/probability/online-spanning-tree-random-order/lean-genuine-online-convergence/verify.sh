#!/usr/bin/env bash
set -euo pipefail
self="$(cd -- "$(dirname -- "$0")" && pwd -P)"
[ "$#" -ge 1 ] && [ "$#" -le 4 ] || { echo "Usage: $0 /path/to/prepared/.lake/packages [deterministic-control directory] [genuine-auxiliary-limit directory] [genuine-repair directory]" >&2; exit 2; }
deps="$(cd -- "$1" && pwd -P)"
control="$(cd -- "${2:-"$self/../lean-deterministic-control"}" && pwd -P)"
auxiliary="$(cd -- "${3:-"$self/../lean-genuine-auxiliary-limit"}" && pwd -P)"
repair="$(cd -- "${4:-"$self/../lean-genuine-repair"}" && pwd -P)"
lean_bin="$(ELAN_TOOLCHAIN="$(cat "$self/lean-toolchain")" elan which lean)"
[ "$("$lean_bin" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
check_deps() {
  while read -r expected name; do
    [ "$(git -C "$deps/$name" rev-parse HEAD)" = "$expected" ]
    [ -z "$(git -C "$deps/$name" status --porcelain --untracked-files=no)" ]
    if [ "$name" != Cli ]; then test -d "$deps/$name/.lake/build/lib/lean"; fi
  done < "$self/Dependencies.git"
  while IFS= read -r module; do
    name="$(printf '%s' "$module" | tr . /)"
    test -r "$deps/mathlib/.lake/build/lib/lean/$name.olean"
  done < "$self/DirectMathlibImports.txt"
}
origin() {
  case "$1" in
    control) printf '%s\n' "$control" ;;
    auxiliary) printf '%s\n' "$auxiliary" ;;
    repair) printf '%s\n' "$repair" ;;
    online) printf '%s\n' "$self" ;;
    *) exit 1 ;;
  esac
}
check_deps
while read -r provider name expected; do
  src="$(origin "$provider")/$name"
  [ "$(git hash-object "$src")" = "$expected" ]
  test ! -e "$work/$name"
  cp -- "$src" "$work/$name"
  [ "$(git hash-object "$work/$name")" = "$expected" ]
done < "$self/BuildPlan.txt"
LEAN_PATH="$work"
while read -r expected name; do
  if [ -d "$deps/$name/.lake/build/lib/lean" ]; then LEAN_PATH="$LEAN_PATH:$deps/$name/.lake/build/lib/lean"; fi
done < "$self/Dependencies.git"
export LEAN_PATH
cd -- "$work"
while read -r _ name _hash; do
  if [ "$name" = VerifyActualOnline.lean ]; then
    "$lean_bin" -j1 -o VerifyActualOnline.olean "$name" > audit.log || { cat audit.log >&2; exit 1; }
    cat audit.log
  else
    "$lean_bin" -j1 -o "${name%.lean}.olean" "$name"
  fi
done < "$self/BuildPlan.txt"
python3 - <<'PY'
import re
from pathlib import Path
names = {
    "actualOnlineSpanning_convergence_and_enclosure", "actualOnline_brackets_arbitrarily_narrow",
    "actualOnlineSpanningValue_converges", "trueSpanning_repair_upper",
    "actual_spanning_inf_lower_comparison", "actualControl_time_compression",
    "actualSafeguardDecision_measurable", "exactSafeguard_fullReplay",
    "safeguardSpend_chronological_equals_shadow",
}
log = Path("audit.log").read_text()
matches = re.findall(r"'AABFluid\.(\w+)' depends on axioms:\s*\[([^\]]*)\]", log)
assert len(matches) == len(names) and {name for name, _ in matches} == names, "proof audit incomplete"
for _, raw in matches:
    assert set(x.strip() for x in raw.split(",")) <= {"propext", "Classical.choice", "Quot.sound"}, raw
PY
while read -r provider name expected; do
  [ "$(git hash-object "$work/$name")" = "$expected" ]
  [ "$(git hash-object "$(origin "$provider")/$name")" = "$expected" ]
  test -r "${name%.lean}.olean"
done < "$self/BuildPlan.txt"
check_deps
