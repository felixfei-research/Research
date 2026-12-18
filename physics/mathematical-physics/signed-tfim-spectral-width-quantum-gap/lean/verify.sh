#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.24.0
lean --version | grep -F 'version 4.24.0'
if [[ -e .lake/build ]]; then printf 'Run in a clean checkout (existing .lake/build).\n' >&2; exit 1; fi
python3 - <<'PY'
import json
want={"mathlib":"f897ebcf72cd16f89ab4577d0c826cd14afaafc7","plausible":"dfd06ebfe8d0e8fa7faba9cb5e5a2e74e7bd2805","LeanSearchClient":"99657ad92e23804e279f77ea6dbdeebaa1317b98","importGraph":"d768126816be17600904726ca7976b185786e6b9","proofwidgets":"556caed0eadb7901e068131d1be208dd907d07a2","aesop":"725ac8cd67acd70a7beaf47c3725e23484c1ef50","Qq":"dea6a3361fa36d5a13f87333dc506ada582e025c","batteries":"8da40b72fece29b7d3fe3d768bac4c8910ce9bee","Cli":"91c18fa62838ad0ab7384c03c9684d99d306e1da"}
have={x['name']:x['rev'] for x in json.load(open('lake-manifest.json'))['packages']}
assert have==want, (have,want)
PY
for f in *.lean; do
  if grep -En '(^|[^A-Za-z0-9_])(sorry|admit|axiom|unsafe|native_decide|ofReduceBool|trustCompiler)([^A-Za-z0-9_]|$)' "$f"; then
    printf 'Review the above source token before counting this verification.\n' >&2; exit 1
  fi
done
lake exe cache get
lake build
python3 - <<'PY'
import json,subprocess
for p in json.load(open('lake-manifest.json'))['packages']:
 d='.lake/packages/'+p['name']
 assert subprocess.check_output(['git','-C',d,'rev-parse','HEAD'],text=True).strip()==p['rev'],d
 assert not subprocess.check_output(['git','-C',d,'status','--porcelain','--untracked-files=no'],text=True).strip(),d
PY
lake env lean StatementAudit.lean
