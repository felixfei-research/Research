#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
: "${ENDO_PUBLIC_CHECKOUT:?set to a Git checkout containing the immutable public dependency revision}"
: "${ENDO_PACKAGES_DIR:?set to the prepared compiled Git package directory}"
PUBLIC_PIN=f564435603025748e0dd50d060536639fc8f3b09
COMPILER=797c613eb9b6d4ec95db23e3e00af9ac6657f24b
PROJECT=mathematics/analysis/minkowski-measurable-jordan-drum-no-second-weyl-coefficient
LEAN=${ENDO_LEAN:-lean}
test "$("$LEAN" --short-version)" = 4.24.0
test "$("$LEAN" --githash)" = "$COMPILER"
(cd "$ROOT"; shasum -a 256 -c SHA256SUMS)
S=$(mktemp -d)
trap 'rm -rf -- "$S"' EXIT
: > "$S/deps.list"
while IFS=$'\t' read -r hash relative; do
  name=${relative##*/}
  ref="$PUBLIC_PIN:$PROJECT/$relative"
  test "$(git -C "$ENDO_PUBLIC_CHECKOUT" rev-parse "$ref")" = "$hash"
  git -C "$ENDO_PUBLIC_CHECKOUT" show "$ref" > "$S/$name"
  test "$(git hash-object "$S/$name")" = "$hash"
  case "$name" in *.lean) printf '%s\n' "${name%.lean}" >> "$S/deps.list";; esac
done < "$ROOT/PUBLIC-DEPENDENCIES.tsv"
python3 - "$S/lake-manifest.json" > "$S/packages.tsv" <<'PY'
import json,sys
with open(sys.argv[1]) as fh:
    packages=json.load(fh)["packages"]
if len(packages)!=9:
    raise SystemExit("expected precisely nine pinned packages")
for p in packages:
    print(p["name"],p["rev"],sep="\t")
PY
LIB="$S"
while IFS=$'\t' read -r name rev; do
  p="$ENDO_PACKAGES_DIR/$name"
  test "$(git -C "$p" rev-parse HEAD)" = "$rev"
  test -z "$(git -C "$p" status --porcelain --untracked-files=no)"
  test -d "$p/.lake/build/lib/lean"
  LIB="$LIB:$p/.lake/build/lib/lean"
done < "$S/packages.tsv"
export LEAN_PATH="$LIB"
while IFS= read -r m; do
  (cd "$S"; "$LEAN" -j1 -s65536 -o "$m.olean" "$m.lean")
done < "$S/deps.list"
while IFS= read -r m; do
  cp "$ROOT/$m.lean" "$S/$m.lean"
  (cd "$S"; "$LEAN" -j1 -s65536 -o "$m.olean" "$m.lean")
done < "$ROOT/MODULES.txt"
cp "$ROOT/VerifyEndoJordanGeometry.lean" "$S/"
(cd "$S"; "$LEAN" -j1 -s65536 VerifyEndoJordanGeometry.lean) > "$S/audit.log" 2>&1 || { cat "$S/audit.log"; exit 1; }
cat "$S/audit.log"
python3 - "$S/audit.log" <<'PY'
import re,sys
text=open(sys.argv[1]).read()
if "sorryAx" in text or "error:" in text:
    raise SystemExit("unverified audit")
names=["jordan_geometry_all_D","printed_jordan_geometry","actual_assembled_connected","actual_printed_boundary_is_jordan","euclidean_actual_boundary_dim_one","actual_joined_inner_tube_limit","actual_full_boundary_tube_limit","actual_exterior_volume_bound","tubeExponent_eq"]
for n in names:
    pattern=rf"'EndoJordan\.{n}' depends on axioms:\s*\[([^\]]+)\]"
    hits=re.findall(pattern,text)
    if len(hits)!=1 or {x.strip() for x in hits[0].split(",")} != {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("unexpected axiom report: "+n)
PY
