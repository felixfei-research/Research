#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PACKAGES:?point to prepared clean locked Lake packages}"
: "${LEAN_BIN:=lean}"
: "${GIBBS_EXISTENCE_DIR:?point to the exact Gibbs existence sibling source directory}"
GIBBS_EXISTENCE_DIR="$(cd -- "$GIBBS_EXISTENCE_DIR" && pwd -P)"
export GIBBS_EXISTENCE_DIR
case "$LEAN_BIN" in /*) ;; *) LEAN_BIN=$(command -v "$LEAN_BIN");; esac
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
here="$(cd -- "$(dirname -- "$0")" && pwd -P)"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
cd -- "$here"
python3 - <<'PY'
import hashlib
from pathlib import Path
import os
base = Path(os.environ["GIBBS_EXISTENCE_DIR"])
for line in Path("baseline-sources.sha256").read_text().splitlines():
    digest, name = line.split("  ",1)
    if hashlib.sha256((base / name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"baseline checksum mismatch: {name}")
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ",1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"checksum mismatch: {name}")
PY
check_deps() {
  paths=""
  while read -r package rev; do
    dep="$LEAN_PACKAGES/$package"
    test "$(GIT_OPTIONAL_LOCKS=0 git -C "$dep" rev-parse HEAD)" = "$rev"
    test -z "$(GIT_OPTIONAL_LOCKS=0 git -C "$dep" status --porcelain --untracked-files=normal)"
    out="$dep/.lake/build/lib/lean"
    if test ! -d "$out"; then
      test "$package" = Cli
      continue
    fi
    if test -z "$paths"; then paths="$out"; else paths="$paths:$out"; fi
  done < "$GIBBS_EXISTENCE_DIR/dependency-revisions.txt"
  test "$(wc -l < "$GIBBS_EXISTENCE_DIR/dependency-revisions.txt" | tr -d ' ')" = 9
}
LEAN_PACKAGES="$(cd -- "$LEAN_PACKAGES" && pwd -P)"
check_deps
while read -r digest source; do
  case "$source" in *.lean) cp -- "$GIBBS_EXISTENCE_DIR/$source" "$tmp/" ;; esac
done < baseline-sources.sha256
cp -- ./*.lean build-order.txt "$tmp/"
cd -- "$tmp"
export LEAN_PATH="$tmp:$paths"
while IFS= read -r m; do
  "$LEAN_BIN" -j1 -o "$m.olean" "$m.lean" | tee -a replay.log
  test -s "$m.olean"
done < build-order.txt
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
check_deps
python3 - <<'PY'
import re
from pathlib import Path
out = Path("replay.log").read_text()
expected = {
    "GibbsFit.Binary.exact_binary_finite_range_pressure_fit",
    "GibbsFit.Binary.exact_binary_fit_of_actual_bernoulli_pressure",
    "GibbsFit.Binary.literal_bernoulli_log_sum",
    "GibbsFit.Binary.exact_fit_full_support_stationary_binary_process",
    "GibbsFit.Binary.exact_fit_of_stationary_binary_expectation",
    "GibbsFit.Binary.exact_stationary_gibbs_fit_unique_modulo_physical_equivalence",
}
lines = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]+)\]",out)
allowed = {"propext","Classical.choice","Quot.sound"}
if len(lines)!=len(expected) or {name for name, _ in lines}!=expected:
    raise SystemExit("Missing or unexpected theorem audit")
for name, values in lines:
    if set(map(str.strip,values.split(","))) != allowed:
        raise SystemExit(f"Unexpected axioms: {name}: {values}")
print("Verified all six endpoints with standard axioms only.")
PY
