#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake --version
if [[ ${1:-} != --offline ]]; then
  lake exe cache get Mathlib.Algebra.Polynomial.Roots Mathlib.Order.Interval.Set.Infinite \
    Mathlib.Data.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
fi
python3 - <<'PY'
import json, pathlib, subprocess
for dep in json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]:
    name, rev = dep["name"], dep["rev"]
    head = subprocess.check_output(["git", "-C", ".lake/packages/" + name, "rev-parse", "HEAD"], text=True).strip()
    if head != rev:
        raise SystemExit(f"Revision mismatch for {name}: {head} != {rev}")
PY
lake build
proof_log=$(mktemp)
trap 'rm -f "$proof_log"' EXIT
lake env lean StatementAudit.lean | tee "$proof_log"
python3 - "$proof_log" <<'PY'
from pathlib import Path
import re, sys
for source in Path(".").glob("*.lean"):
    if re.search(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe|extern)\b", source.read_text()):
        raise SystemExit(f"Unexpected proof placeholder or trust declaration in {source}")
names = re.findall(r"^#print axioms (\S+)$", Path("StatementAudit.lean").read_text(), re.M)
assert len(names) == 4
output = Path(sys.argv[1]).read_text()
records = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output))
records.update({name: "" for name in re.findall(r"'([^']+)' does not depend on any axioms", output)})
for name in names:
    if name not in records or set(filter(None, records[name].split(", "))) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Missing or unexpected axioms for {name}")
print("PASS: four exact statements audited, only standard Lean axioms, no proof escapes.")
PY
