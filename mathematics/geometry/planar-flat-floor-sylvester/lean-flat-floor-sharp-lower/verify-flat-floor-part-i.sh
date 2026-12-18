#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
: "${SYLVESTER_PACKAGES_DIR:?set to a prepared compiled Git package directory}"
LEAN=${SYLVESTER_LEAN:-lean}
test "$("$LEAN" --short-version)" = 4.24.0
test "$("$LEAN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
(cd "$ROOT"; shasum -a 256 -c SHA256SUMS)
S=$(mktemp -d)
trap 'rm -rf -- "$S"' EXIT
python3 - "$ROOT/lake-manifest.json" > "$S/packages.tsv" <<'PY'
import json,sys
with open(sys.argv[1]) as fh:
    packages=json.load(fh)["packages"]
if len(packages)!=9 or len({p["name"] for p in packages})!=9:
    raise SystemExit("expected nine pinned packages")
for p in packages:
    print(p["name"],p["rev"],sep="\t")
PY
LIB="$S"
while IFS=$'\t' read -r name rev; do
  p="$SYLVESTER_PACKAGES_DIR/$name"
  test "$(git -C "$p" rev-parse HEAD)" = "$rev"
  test -z "$(git -C "$p" status --porcelain --untracked-files=no)"
  if [ "$name" != Cli ]; then
    test -d "$p/.lake/build/lib/lean"
    LIB="$LIB:$p/.lake/build/lib/lean"
  fi
done < "$S/packages.tsv"
export LEAN_PATH="$LIB"
while IFS= read -r m; do
  cp "$ROOT/$m.lean" "$S/$m.lean"
  (cd "$S"; "$LEAN" -j1 -s65536 -o "$m.olean" "$m.lean")
done < "$ROOT/MODULES.txt"
cp "$ROOT/VerifySylvesterFlatFloorPartI.lean" "$S/"
(cd "$S"; "$LEAN" -j1 -s65536 VerifySylvesterFlatFloorPartI.lean) > "$S/audit.log" 2>&1 || { cat "$S/audit.log"; exit 1; }
cat "$S/audit.log"
python3 - "$S/audit.log" <<'PY'
import re,sys
with open(sys.argv[1]) as fh:
    text=fh.read()
if "sorryAx" in text or "error:" in text:
    raise SystemExit("invalid Lean audit")
names=["original_flat_floor_sharp","original_flat_floor_lower","normalized_flat_floor_strict",
       "normalized_triangle_probability","actual_highest_recurrence_iid"]
for n in names:
    pattern=rf"'SylvesterTriangle\.{n}' depends on axioms:\s*\[([^\]]+)\]"
    hits=re.findall(pattern,text)
    if len(hits)!=1 or set(x.strip() for x in hits[0].split(","))!={"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("unexpected axiom report: "+n)
PY
