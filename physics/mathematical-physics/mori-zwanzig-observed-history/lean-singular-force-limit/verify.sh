#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
M=$(cd "${1:?official Mori-Zwanzig project source directory required}" && pwd)
P=$(cd "${2:?prepared .lake/packages directory required}" && pwd)
L=${LEAN_BIN:-lean}
[[ "$("$L" --short-version)" == 4.24.0 ]]
[[ "$("$L" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
W=$(mktemp -d "${TMPDIR:-/tmp}/mz-singular-limit.XXXXXX")
trap 'rm -rf "$W"' EXIT
paths=()
while IFS=$'\t' read -r package commit; do
  [[ "$(git -C "$P/$package" rev-parse HEAD)" == "$commit" ]]
  [[ -z "$(git -C "$P/$package" status --porcelain --untracked-files=no)" ]]
  if [[ -d "$P/$package/.lake/build/lib/lean" ]]; then
    paths+=("$P/$package/.lake/build/lib/lean")
  elif [[ "$package" != Cli ]]; then
    printf 'Missing prepared packages: %s\n' "$package" >&2
    exit 1
  fi
done < "$D/DEPENDENCIES.txt"
export LEAN_PATH="$W${MZ_PREBUILT_PATH:+:$MZ_PREBUILT_PATH}:$(IFS=:; echo "${paths[*]}")"
cd "$W"
build() {
  "$L" -j1 -s65536 -o "$1.olean" "$1.lean"
}
while IFS=$'\t' read -r mod blob rel; do
  [[ "$(git hash-object --no-filters "$M/$rel")" == "$blob" ]]
  if [[ -z "${MZ_PREBUILT_PATH:-}" ]]; then
    cp "$M/$rel" "$mod.lean"
    build "$mod"
  fi
done < "$D/UPSTREAM.tsv"
while IFS= read -r mod; do
  cp "$D/$mod.lean" "$mod.lean"
  build "$mod"
done < "$D/build-order.txt"
cp "$D/VerifySingularForceLimit.lean" .
"$L" -j1 -s65536 VerifySingularForceLimit.lean | tee audit.log
if grep -Eq 'sorryAx|\[.*[Mm]etavariable' audit.log; then
  echo 'Nonstandard audit output' >&2
  exit 1
fi
grep -Fq "'MZResidue.h8_actual_hidden_and_singular_force_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
