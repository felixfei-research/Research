#!/usr/bin/env bash
set -euo pipefail
self="$(cd -- "$(dirname -- "$0")" && pwd -P)"
[ "$#" -ge 1 ] && [ "$#" -le 2 ] || { echo "Usage: $0 /path/to/prepared/.lake/packages [deterministic-control directory]" >&2; exit 2; }
deps="$(cd -- "$1" && pwd -P)"
providers="$(cd -- "${2:-"$self/../lean-deterministic-control"}" && pwd -P)"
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
verify_sources() {
  local root="$1" manifest="$2" expected name
  while read -r expected name; do
    [ "$(git hash-object "$root/$name")" = "$expected" ]
  done < "$manifest"
}
check_deps
verify_sources "$providers" "$self/ProviderSources.git"
verify_sources "$self" "$self/Sources.git"
while IFS= read -r name; do cp -- "$providers/$name" "$work/$name"; done < "$self/ProviderOrder.txt"
while IFS= read -r name; do cp -- "$self/$name" "$work/$name"; done < "$self/BuildOrder.txt"
verify_sources "$work" "$self/ProviderSources.git"
verify_sources "$work" "$self/Sources.git"
LEAN_PATH="$work"
while read -r expected name; do
  if [ -d "$deps/$name/.lake/build/lib/lean" ]; then LEAN_PATH="$LEAN_PATH:$deps/$name/.lake/build/lib/lean"; fi
done < "$self/Dependencies.git"
export LEAN_PATH
cd -- "$work"
while IFS= read -r name; do "$lean_bin" -j1 -o "${name%.lean}.olean" "$name"; done < "$self/ProviderOrder.txt"
while IFS= read -r name; do
  if [ "$name" = VerifyGenuineFluid.lean ]; then
    "$lean_bin" -j1 -o "${name%.lean}.olean" "$name" > audit.log || { cat audit.log >&2; exit 1; }
    cat audit.log
  else
    "$lean_bin" -j1 -o "${name%.lean}.olean" "$name"
  fi
done < "$self/BuildOrder.txt"
python3 - <<'PY'
import re
from pathlib import Path
log = Path("audit.log").read_text()
names = {
    "genuine_uniform_clock_auxiliary_value_limit", "genuine_auxiliary_mixture_inf_eq",
    "genuine_expected_lower_quantitative", "threshold_expected_upper_quantitative",
    "terminal_gap_at_most_one",
}
matches = re.findall(r"'AABFluid\.([\w]+)' depends on axioms:\s*\[([^\]]*)\]", log)
assert len(matches)==len(names) and {name for name,_ in matches}==names, "theorem audit incomplete"
for _, raw in matches:
    assert set(x.strip() for x in raw.split(",")) <= {"propext", "Classical.choice", "Quot.sound"}, raw
PY
verify_sources "$work" "$self/ProviderSources.git"
verify_sources "$work" "$self/Sources.git"
check_deps
