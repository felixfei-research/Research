#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd -- "$(dirname -- "$0")" && pwd)
: "${NONMONGE_PACKAGES_DIR:?set to a prepared compiled Git package directory}"
LEAN=${NONMONGE_LEAN:-lean}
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
  p="$NONMONGE_PACKAGES_DIR/$name"
  test "$(git -C "$p" rev-parse HEAD)" = "$rev"
  test -z "$(git -C "$p" status --porcelain --untracked-files=no)"
  if [ "$name" != Cli ]; then
    test -d "$p/.lake/build/lib/lean"
    LIB="$LIB:$p/.lake/build/lib/lean"
  fi
done < "$S/packages.tsv"
export LEAN_PATH="$LIB"
for m in NonMongePlan NonMongeObstruction NonMongeCoulomb NonMongeMain NonMongeBump NonMongeSymmetry; do
  cp "$ROOT/$m.lean" "$S/"
  if ! (cd "$S"; "$LEAN" -j1 -s65536 -o "$m.olean" "$m.lean") > "$S/$m.log" 2>&1; then
    cat "$S/$m.log"; exit 1
  fi
  cat "$S/$m.log"
done
python3 - "$S" <<'AUDIT'
import pathlib,re,sys
text="\n".join(p.read_text() for p in pathlib.Path(sys.argv[1]).glob("*.log"))
expected="plan_value minimum_and_contact modified_data_no_monge central_probability bump_modified_data_no_monge optimalPlan_symmetric optimalPlan_marginal₁ optimalPlan_marginal₂ optimalPlan_marginal₃ no_deterministic_second".split()
if "sorryAx" in text or "error:" in text:
    raise SystemExit("invalid Lean audit")
for name in expected:
    pat=rf"'NonMongeCoulomb[.]{name}' depends on axioms:\s*\[([^\]]+)\]"
    result=re.findall(pat,text)
    if len(result)!=1 or {x.strip() for x in result[0].split(",")}!={"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("unexpected Lean axiom report: "+name)
print("NONMONGE_PREPARED_REPLAY_PASS")
AUDIT
