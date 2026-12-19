#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
: "${MZOH_PUBLIC_ROOT:?}" "${MZOH_GRAPH_SOURCE:?}" "${MZOH_GRAPH_OLEANS:?}" "${MZOH_LEGACY_OLEANS:?}" "${MZOH_PACKAGES_DIR:?}"
LEAN=${MZOH_LEAN:-lean}
test "$("$LEAN" --short-version)" = 4.24.0
test "$("$LEAN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
(cd "$ROOT"; shasum -a 256 -c SHA256SUMS)
(cd "$MZOH_GRAPH_SOURCE"; shasum -a 256 -c "$ROOT/GRAPH-SHA256SUMS")
while IFS=$'\t' read -r module sha rel; do
  test "$(git hash-object "$MZOH_PUBLIC_ROOT/$rel")" = "$sha"
done < "$ROOT/PUBLIC-PROVIDERS.tsv"
S=$(mktemp -d)
trap 'rm -rf -- "$S"' EXIT
python3 - "$ROOT/lake-manifest.json" > "$S/packages.tsv" <<'PY'
import json,sys
with open(sys.argv[1]) as fh:
    packages=json.load(fh)["packages"]
assert len(packages)==9 and len({p["name"] for p in packages})==9
for p in packages:
    print(p["name"],p["rev"],sep="\t")
PY
LIB="$S:$MZOH_GRAPH_OLEANS:$MZOH_LEGACY_OLEANS"
while IFS=$'\t' read -r name rev; do
  p="$MZOH_PACKAGES_DIR/$name"
  test "$(git -C "$p" rev-parse HEAD)" = "$rev"
  test -z "$(git -C "$p" status --porcelain --untracked-files=no)"
  if [ "$name" != Cli ]; then
    test -d "$p/.lake/build/lib/lean"
    LIB="$LIB:$p/.lake/build/lib/lean"
  fi
done < "$S/packages.tsv"
export LEAN_PATH="$LIB"
for mod in MZUnrestrictedObservedH5 MZUnrestrictedObservedH4; do
  cp "$ROOT/$mod.lean" "$S/"
  (cd "$S"; "$LEAN" -j1 -s65536 -o "$mod.olean" "$mod.lean")
done
cp "$ROOT/MZUnrestrictedObservedAudit.lean" "$S/"
(cd "$S"; "$LEAN" -j1 -s65536 MZUnrestrictedObservedAudit.lean) > "$S/audit.log" 2>&1 || { cat "$S/audit.log"; exit 1; }
cat "$S/audit.log"
python3 - "$S/audit.log" <<'PY'
import re,sys
text=open(sys.argv[1]).read()
assert "sorryAx" not in text and "error:" not in text
for n in ('MZFeedbackUnrestricted.original_unrestricted_H4','MZFeedbackUnrestricted.original_unrestricted_H5'):
    hits=re.findall(rf"'{re.escape(n)}' depends on axioms:\s*\[([^\]]+)\]",text)
    assert len(hits)==1 and set(x.strip() for x in hits[0].split(','))=={'propext','Classical.choice','Quot.sound'},n
PY
