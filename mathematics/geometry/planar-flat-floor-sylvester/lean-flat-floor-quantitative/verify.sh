#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
[[ "$(lean --short-version)" == 4.24.0 ]]
[[ "$(lean --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
if [[ -z "${MATHLIB_LEAN_PATH:-}" ]]; then MATHLIB_LEAN_PATH="$(lake env printenv LEAN_PATH)"; fi
export LEAN_PATH="$work:$MATHLIB_LEAN_PATH"
check() {
  local m=$1
  echo "Checking $m"
  lean -j1 -s65536 -o "$work/$m.olean" "$m.lean"
}
for module in SylvesterGeometry SylvesterGrid SylvesterBoxes SylvesterMeasure \
  SylvesterWitnessBase SylvesterOrderBase SylvesterFloor SylvesterFullEvent \
  SylvesterPentagonIdentity SylvesterFastCheck SylvesterQuantRuns SylvesterQuantBridge; do
  check "$module"
done
for i in $(seq 0 24); do check "$(printf 'SylvesterQuantR%02d' "$i")"; done
check SylvesterQuantCount
check SylvesterQuantEndpoint
lean -j1 -s65536 VerifySylvesterExact.lean > "$work/audit.log"
cat "$work/audit.log"
[[ "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$work/audit.log")" == 4 ]]
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$work/audit.log"
