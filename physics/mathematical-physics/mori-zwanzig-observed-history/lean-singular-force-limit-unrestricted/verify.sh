#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
: "${MZH8_PUBLIC_ROOT:?}" "${MZH8_PROVIDER_OLEANS:?}" "${MZH8_PACKAGES_DIR:?}"
LEAN=${MZH8_LEAN:-lean}
test "$("$LEAN" --short-version)" = 4.24.0
test "$("$LEAN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
(cd "$ROOT"; shasum -a 256 -c SHA256SUMS)
P="$MZH8_PUBLIC_ROOT/physics/mathematical-physics/mori-zwanzig-observed-history"
O="$P/lean-observed-unrestricted"
test "$(git hash-object "$O/lake-manifest.json")" = 758c2d918403321205e13f8333d3c89b86df4983
while IFS=$'\t' read -r module sha rel; do
  test "$(git hash-object "$MZH8_PUBLIC_ROOT/$rel")" = "$sha"
done < "$ROOT/PROVIDERS.tsv"
S=$(mktemp -d)
trap 'rm -rf -- "$S"' EXIT
python3 - "$O/lake-manifest.json" > "$S/packages.tsv" <<'PY'
import json,sys
with open(sys.argv[1]) as fh:
    packages=json.load(fh)["packages"]
assert len(packages)==9 and len({p["name"] for p in packages})==9
for p in packages:
    print(p["name"],p["rev"],sep="\t")
PY
LIB="$S:$MZH8_PROVIDER_OLEANS"
while IFS=$'\t' read -r name rev; do
  p="$MZH8_PACKAGES_DIR/$name"
  test "$(git -C "$p" rev-parse HEAD)" = "$rev"
  test -z "$(git -C "$p" status --porcelain --untracked-files=no)"
  if [ "$name" != Cli ]; then
    test -d "$p/.lake/build/lib/lean"
    LIB="$LIB:$p/.lake/build/lib/lean"
  fi
done < "$S/packages.tsv"
export LEAN_PATH="$LIB"
for suffix in Laplace Core Strong Actual Pivot; do
  m="MZUnrestrictedH8$suffix"
  cp "$ROOT/$m.lean" "$S/"
  (cd "$S"; "$LEAN" -j1 -s65536 -o "$m.olean" "$m.lean")
done
cp "$ROOT/MZUnrestrictedH8Audit.lean" "$S/"
(cd "$S"; "$LEAN" -j1 -s65536 MZUnrestrictedH8Audit.lean) > "$S/audit.log" 2>&1 || { cat "$S/audit.log"; exit 1; }
cat "$S/audit.log"
python3 - "$S/audit.log" <<'PY'
import re,sys
text=open(sys.argv[1]).read()
assert "sorryAx" not in text and "error:" not in text
names=['h8_unrestricted_original_pivot_and_hidden_orbit','h8_unrestricted_initialized_feedback_laplace_graph',
       'h8_unrestricted_feedback_resolvent_core','h8_unrestricted_actual_strong_resolvent',
       'h8_unrestricted_actual_hidden_and_singular_force_uniform']
for n in names:
    hits=re.findall(rf"'MZFeedbackUnrestricted\.{re.escape(n)}' depends on axioms:\s*\[([^\]]+)\]",text)
    assert len(hits)==1 and set(x.strip() for x in hits[0].split(','))=={'propext','Classical.choice','Quot.sound'},n
PY
