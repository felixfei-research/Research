#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
[[ "$(lean --short-version)" == 4.24.0 ]]
[[ "$(lean --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS; else shasum -a 256 -c SHA256SUMS; fi
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
if [[ -n "${MATHLIB_LEAN_PATH:-}" ]]; then
  export LEAN_PATH="$work:$MATHLIB_LEAN_PATH"
  for module in MZBlockBiasDraft MZBlockBiasCellDraft MZBlockBiasPointDraft MZBlockBiasMainDraft MZBlockBiasEndpointDraft; do
    lean -j1 -s65536 -o "$work/$module.olean" "$module.lean"
  done
  lean -j1 -s65536 VerifyPositiveBlockBias.lean > "$work/audit.log"
else
  lake build
  lake env lean -j1 -s65536 VerifyPositiveBlockBias.lean > "$work/audit.log"
fi
cat "$work/audit.log"
[[ "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$work/audit.log")" == 3 ]]
! grep -Eq 'sorryAx|Lean.ofReduceBool' "$work/audit.log"
