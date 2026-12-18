#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
lake env bash -c '
  set -euo pipefail
  out="$1"
  shift
  export LEAN_PATH="$out:${LEAN_PATH:-}"
  for module in "$@"; do
    echo "Checking $module"
    lean -j1 -s65536 -o "$out/$module.olean" "$module.lean"
  done
' bash "$build" SylvesterGeometry SylvesterGrid SylvesterBoxes SylvesterMeasure SylvesterWitnessBase SylvesterFloor SylvesterBatch00 SylvesterBatch01 SylvesterBatch02 SylvesterBatch03 SylvesterBatch04 SylvesterBatch05 SylvesterBatch06 SylvesterBatch07 SylvesterBatch08 SylvesterBatch09 SylvesterBatch10 SylvesterBatch11 SylvesterBatch12 SylvesterOrderBase SylvesterOrder00 SylvesterOrder01 SylvesterOrder02 SylvesterOrder03 SylvesterOrder04 SylvesterOrder05 SylvesterOrder06 SylvesterOrder07 SylvesterOrder08 SylvesterOrder09 SylvesterOrder10 SylvesterOrder11 SylvesterOrder12 SylvesterAssemble SylvesterFinal
