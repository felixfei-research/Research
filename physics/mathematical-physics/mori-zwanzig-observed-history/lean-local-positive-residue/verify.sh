#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
[[ "$(lean --short-version)" == '4.24.0' ]]
[[ "$(lean --githash)" == '797c613eb9b6d4ec95db23e3e00af9ac6657f24b' ]]
[[ -n "${LEAN_PATH:-}" ]] || { echo "Run under lake env with the pinned Mathlib build" >&2; exit 2; }
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
for module in MZResidueAngular MZResidueLaplace MZResidueMeromorphic MZResidueRange MZResidueSemigroup MZResidueLocal MZResidueObserved; do
  lean -j1 -s65536 -o "$out/$module.olean" "$module.lean"
done
lean -j1 -s65536 Verify.lean
