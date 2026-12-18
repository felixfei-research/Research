#!/usr/bin/env bash
set -euo pipefail
: "${GIBBS_EXISTENCE_DIR:?set the existing exact finite-range optimizer source directory}"
: "${GIBBS_UNIQUENESS_DIR:?set the existing exact uniqueness source directory}"
: "${GIBBS_FLIP_DIR:?set the existing finite flip source directory}"
: "${LEAN_PACKAGES:?set prepared clean locked dependency checkouts}"
: "${LEAN_BIN:=lean}"
case "$LEAN_BIN" in /*) ;; *) LEAN_BIN=$(command -v "$LEAN_BIN");; esac
test "$("$LEAN_BIN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
here="$(cd -- "$(dirname -- "$0")" && pwd -P)"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export GIBBS_EXISTENCE_DIR="$(cd -- "$GIBBS_EXISTENCE_DIR" && pwd -P)"
export GIBBS_UNIQUENESS_DIR="$(cd -- "$GIBBS_UNIQUENESS_DIR" && pwd -P)"
export GIBBS_FLIP_DIR="$(cd -- "$GIBBS_FLIP_DIR" && pwd -P)"
export STAGE_OUT="$tmp"
cd -- "$here"
python3 - <<'PY'
import hashlib, os, shutil
from pathlib import Path
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ",1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise SystemExit(f"mismatching stage file: {name}")
for line in Path("baseline-sources.tsv").read_text().splitlines():
    source, rest = line.split(" ",1)
    digest, name = rest.split("  ",1)
    p = Path(os.environ[f"GIBBS_{source}_DIR"]) / name
    if hashlib.sha256(p.read_bytes()).hexdigest()!=digest:
        raise SystemExit(f"mismatching baseline: {source}/{name}")
    if name.endswith(".lean"):
        shutil.copyfile(p,Path(os.environ["STAGE_OUT"]) / name)
PY
cp -- ./*.lean build-order.txt "$tmp/"
LEAN_PACKAGES="$(cd -- "$LEAN_PACKAGES" && pwd -P)"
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
check_deps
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
    "GibbsFit.Binary.exact_physical_quotient_controls_periodic_flip",
    "GibbsFit.Binary.exact_stage_coeff_bound",
    "GibbsFit.Binary.stationary_minimizer_uniform_strip_gap",
    "GibbsFit.Binary.actual_finite_stage_exclusion_thermal_target",
    "GibbsFit.Binary.actual_one_stage_exact_fits_all_escape",
}
pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]+)\]",out)
base = {"propext","Classical.choice","Quot.sound"}
for name, values in pairs:
    if not set(map(str.strip,values.split(","))) <= base:
        raise SystemExit(f"Unexpected axioms: {name}: {values}")
if any(sum(name == x for x, _ in pairs) != 1 for name in expected):
    raise SystemExit("Missing or repeated mandatory stage audit")
print("Verified all five required stage endpoints and standard-only dependencies.")
PY
