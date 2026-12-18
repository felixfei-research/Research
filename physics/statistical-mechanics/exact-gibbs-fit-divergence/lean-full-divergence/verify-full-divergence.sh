#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd -P)"
: "${GIBBS_STAGE_DIR:=$here/../lean-one-stage-exclusion}"
: "${GIBBS_NEIGHBORHOOD_DIR:=$here/../lean-stationary-neighborhood}"
: "${GIBBS_EXISTENCE_DIR:=$here/../lean-finite-range-optimizer}"
: "${GIBBS_UNIQUENESS_DIR:=$here/../lean-finite-range-uniqueness}"
: "${GIBBS_FLIP_DIR:=$here/../lean}"
: "${GIBBS_DLR_DIR:=$here/../lean-dlr-dobrushin-comparison}"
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
export GIBBS_STAGE_DIR="$(cd -- "$GIBBS_STAGE_DIR" && pwd -P)"
export GIBBS_NEIGHBORHOOD_DIR="$(cd -- "$GIBBS_NEIGHBORHOOD_DIR" && pwd -P)"
export GIBBS_DLR_DIR="$(cd -- "$GIBBS_DLR_DIR" && pwd -P)"
cd -- "$here"
python3 - <<'PY'
import hashlib, os, shutil
from pathlib import Path
for line in Path("SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ",1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise SystemExit(f"mismatching stage file: {name}")
stage = Path(os.environ["GIBBS_STAGE_DIR"])
for line in Path("ONE-STAGE.sha256").read_text().splitlines():
    digest, name = line.split("  ", 1)
    p = stage / name
    if hashlib.sha256(p.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"mismatching exact one-stage input: {name}")
    if name.endswith(".lean"):
        shutil.copyfile(p, Path(os.environ["STAGE_OUT"]) / name)
neighborhood = Path(os.environ["GIBBS_NEIGHBORHOOD_DIR"])
for line in Path("NEIGHBORHOOD.sha256").read_text().splitlines():
    digest, name = line.split("  ", 1)
    p = neighborhood / name
    if hashlib.sha256(p.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"mismatching exact neighborhood input: {name}")
    if name.endswith(".lean"):
        shutil.copyfile(p, Path(os.environ["STAGE_OUT"]) / name)
dlr = Path(os.environ["GIBBS_DLR_DIR"])
for line in Path("DOBRUSHIN.sha256").read_text().splitlines():
    digest, name = line.split("  ", 1)
    path = dlr / name
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"mismatching exact Dobrushin input: {name}")
    if name.endswith(".lean"):
        shutil.copyfile(path, Path(os.environ["STAGE_OUT"]) / name)
for line in (stage / "baseline-sources.tsv").read_text().splitlines():
    source, rest = line.split(" ",1)
    digest, name = rest.split("  ",1)
    p = Path(os.environ[f"GIBBS_{source}_DIR"]) / name
    if hashlib.sha256(p.read_bytes()).hexdigest()!=digest:
        raise SystemExit(f"mismatching baseline: {source}/{name}")
    if name.endswith(".lean"):
        shutil.copyfile(p,Path(os.environ["STAGE_OUT"]) / name)
PY
cp -- ./*.lean "$tmp/"
cat "$GIBBS_STAGE_DIR/build-order.txt" > "$tmp/build-order.txt"
sed 's/\.lean$//' "$GIBBS_NEIGHBORHOOD_DIR/replay-order.txt" >> "$tmp/build-order.txt"
printf '%s\n' VerifyStationaryNeighborhood >> "$tmp/build-order.txt"
sed 's/\.lean$//' "$GIBBS_DLR_DIR/replay-order.txt" >> "$tmp/build-order.txt"
sed 's/\.lean$//' replay-order.txt >> "$tmp/build-order.txt"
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
    "GibbsFit.Binary.symmetrizedOrbit_integral_eq_anchored",
    "GibbsFit.Binary.actual_all_stage_gibbs_pair_divergence",
    "GibbsFit.Binary.actual_stationary_summable_pair_multisite_DLR",
    "GibbsFit.Binary.actual_pairDLR_iff_full_single_site_specifications",
    "GibbsFit.Binary.actual_stationary_summable_pair_DLR_exists_unique",
    "GibbsFit.Binary.actual_Dobrushin_comparison_for_full_DLR",
}
pairs = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]+)\]",out)
base = {"propext","Classical.choice","Quot.sound"}
for name, values in pairs:
    if not set(map(str.strip,values.split(","))) <= base:
        raise SystemExit(f"Unexpected axioms: {name}: {values}")
if any(sum(name == x for x, _ in pairs) != 2 for name in expected):
    raise SystemExit("Missing or repeated required endpoint audits")
print("Verified all-stage Gibbs-fit divergence and its standard-only dependencies.")
PY
