#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake --version
lake exe cache get Mathlib.Tactic Mathlib.Algebra.Polynomial.Laurent \
  Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors Mathlib.Algebra.Order.Antidiag.Pi \
  Mathlib.Algebra.MvPolynomial.PDeriv Mathlib.RingTheory.Derivation.Lie \
  Mathlib.RingTheory.Localization.FractionRing Mathlib.RingTheory.MvPolynomial.Basic
python3 - <<'PY'
import json, pathlib, subprocess
for dep in json.loads(pathlib.Path("lake-manifest.json").read_text())["packages"]:
    name, revision = dep["name"], dep["rev"]
    real = subprocess.check_output(["git", "-C", ".lake/packages/" + name,
                                    "rev-parse", "HEAD"], text=True).strip()
    if revision != real:
        raise SystemExit(f"Revision mismatch for {name}: {real} != {revision}")
    print(name, revision)
PY
lake build
proof_log=$(mktemp)
trap 'rm -f "$proof_log"' EXIT
lake env lean -t 0 Audit.lean | tee "$proof_log"
python3 - "$proof_log" <<'PY'
from pathlib import Path
import re, sys
sources = list(Path("QuantumPascal").glob("*.lean")) + [Path("QuantumPascal.lean"), Path("Audit.lean")]
for source in sources:
    if re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe|extern)\b', source.read_text()):
        raise SystemExit(f"Unexpected proof placeholder or trust declaration in {source}")
names = re.findall(r'^#print axioms (\S+)$', Path("Audit.lean").read_text(), re.M)
output = Path(sys.argv[1]).read_text()
records = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output))
for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
    records[name] = ""
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in names:
    if name not in records or set(filter(None, records[name].split(", "))) - allowed:
        raise SystemExit(f"Missing or unexpected axioms for {name}")
print("PASS: audited declarations use only standard Lean axioms; project source scan passed.")
PY
