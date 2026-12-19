#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
: "${MZREC_PUBLIC_ROOT:?}" "${MZREC_PROVIDER_OLEANS:?}" "${MZREC_PACKAGES_DIR:?}"
LEAN=${MZREC_LEAN:-lean}
test "$("$LEAN" --short-version)" = 4.24.0
test "$("$LEAN" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
(cd "$ROOT"; shasum -a 256 -c SHA256SUMS)
P="$MZREC_PUBLIC_ROOT/physics/mathematical-physics/mori-zwanzig-observed-history"
G="$P/lean-feedback-unrestricted"
O="$P/lean-observed-unrestricted"
D="$P/lean-single-datum-unrestricted"
test "$(git hash-object "$D/SHA256SUMS")" = 79a1559d1002e8444cef9abb16fc101db1dbbd6f
(cd "$D"; shasum -a 256 -c SHA256SUMS)
test "$(git hash-object "$O/MZUnrestrictedObservedH4.lean")" = 24ba3075f69c1e4250a6545a54c58b29c39481cf
test "$(git hash-object "$O/MZUnrestrictedObservedH5.lean")" = 546237c9540c8dd0f4de46de4f7780a076c1e189
test "$(git hash-object "$O/GRAPH-SHA256SUMS")" = ee0509b156be5accfd0233453261a78e69a12cb9
test "$(git hash-object "$O/PUBLIC-PROVIDERS.tsv")" = c1a63108d22b9f04cb1d11eee6de391e72617bb6
test "$(git hash-object "$O/lake-manifest.json")" = 758c2d918403321205e13f8333d3c89b86df4983
(cd "$G"; shasum -a 256 -c "$O/GRAPH-SHA256SUMS")
while IFS=$'\t' read -r module sha rel; do
  test "$(git hash-object "$MZREC_PUBLIC_ROOT/$rel")" = "$sha"
done < "$O/PUBLIC-PROVIDERS.tsv"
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
LIB="$S:$MZREC_PROVIDER_OLEANS"
while IFS=$'\t' read -r name rev; do
  p="$MZREC_PACKAGES_DIR/$name"
  test "$(git -C "$p" rev-parse HEAD)" = "$rev"
  test -z "$(git -C "$p" status --porcelain --untracked-files=no)"
  if [ "$name" != Cli ]; then
    test -d "$p/.lake/build/lib/lean"
    LIB="$LIB:$p/.lake/build/lib/lean"
  fi
done < "$S/packages.tsv"
export LEAN_PATH="$LIB"
for m in MZUnrestrictedRecoveryWitness MZUnrestrictedRecoveryEstimate MZUnrestrictedRecoveryUniform MZUnrestrictedRecoveryActual; do
  cp "$ROOT/$m.lean" "$S/"
  (cd "$S"; "$LEAN" -j1 -s65536 -o "$m.olean" "$m.lean")
done
cp "$ROOT/MZUnrestrictedRecoveryAudit.lean" "$S/"
(cd "$S"; "$LEAN" -j1 -s65536 MZUnrestrictedRecoveryAudit.lean) > "$S/audit.log" 2>&1 || { cat "$S/audit.log"; exit 1; }
cat "$S/audit.log"
python3 - "$S/audit.log" <<'PY'
import re,sys
text=open(sys.argv[1]).read()
assert "sorryAx" not in text and "error:" not in text
names=['actual_primitive_recovery_and_uniform_hidden_orbit','actual_recovery_estimate','contractive_orbits_uniform_of_primitive']
for n in names:
    hits=re.findall(rf"'MZFeedbackUnrestricted\.{re.escape(n)}' depends on axioms:\s*\[([^\]]+)\]",text)
    assert len(hits)==1 and set(x.strip() for x in hits[0].split(','))=={'propext','Classical.choice','Quot.sound'},n
PY
