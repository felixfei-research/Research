"""Replay the pinned source closure with separately prepared Lake dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
REPO = ROOT
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("--check", action="store_true", help="Check only source fingerprints and dependency order.")
args = ap.parse_args()
manifest = json.loads((ROOT / "MANIFEST-FULL-PROOF.json").read_text())
entries = manifest["entries"]
# Import names are simple file module keys, not filesystem paths.
order = []
for entry in entries:
    mod = entry["module"]
    if not re.fullmatch(r"[A-Za-z0-9_]+", mod) or mod in order:
        raise ValueError(f"Invalid or repeated module: {mod}")
    source = (ROOT / entry["source"]).resolve()
    if source.name != mod + ".lean" or not source.is_file():
        raise ValueError(f"Missing or mismatched source: {mod}")
    b = source.read_bytes()
    if len(b) != entry["bytes"] or hashlib.sha256(b).hexdigest() != entry["sha256"]:
        raise ValueError(f"Source fingerprint differs: {mod}")
    imports = [
        t for line in re.findall(r"(?m)^import\s+([^\n]+)", b.decode("utf-8"))
        for t in line.split("--")[0].split()
    ]
    expected = entry["project_imports"]
    if set(expected) != {d for d in imports if d in {e["module"] for e in entries}}:
        raise ValueError(f"Project import mismatch: {mod}")
    if not set(expected).issubset(order):
        raise ValueError(f"Dependency order violation: {mod}")
    order.append(mod)
print(f"Source closure checked: {len(entries)} modules/audit roots.")
if args.check:
    raise SystemExit(0)

def output(command):
    return subprocess.check_output(command, cwd=ROOT, text=True).strip()
if manifest["lean_commit"] not in output(["lean", "--version"]):
    raise RuntimeError("Incorrect Lean toolchain")
lake = json.loads((ROOT / "lake-manifest.json").read_text())
dep_root = ROOT / lake["packagesDir"]
paths = []
for pkg in lake["packages"]:
    path = dep_root / pkg["name"]
    if output(["git", "-C", str(path), "rev-parse", "HEAD"]) != pkg["rev"]:
        raise RuntimeError(f"Incorrect dependency revision: {pkg['name']}")
    if subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD", "--"],
                      cwd=ROOT).returncode != 0:
        raise RuntimeError(f"Modified tracked dependency source: {pkg['name']}")
    if pkg["name"] == "mathlib":
        if pkg["rev"] != manifest["mathlib_commit"]:
            raise RuntimeError("Incorrect Mathlib revision")
        for module, fp in manifest.get("direct_stock_source_fingerprints", {}).items():
            src = path / (module.replace(".", "/") + ".lean")
            z = src.read_bytes()
            if len(z) != fp["bytes"] or hashlib.sha256(z).hexdigest() != fp["sha256"]:
                raise RuntimeError(f"Stock source fingerprint differs: {module}")
    lib = path / ".lake/build/lib/lean"
    if lib.is_dir():
        paths.append(str(lib.resolve()))
if not paths:
    raise RuntimeError("Prepare the pinned Lake dependency cache first")
standard = {"propext", "Classical.choice", "Quot.sound"}
with tempfile.TemporaryDirectory(prefix="lean-proof-replay-") as tmp:
    build = Path(tmp)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([tmp, *paths])
    all_observed = {}
    for entry in entries:
        mod = entry["module"]
        source = (ROOT / entry["source"]).resolve()
        cmd = ["lean", "-j1", "-M6144"]
        # Copy the exact source to the fresh compile directory so no old project object can be used.
        local = build / source.name
        local.write_bytes(source.read_bytes())
        if not entry["audit_only"]:
            cmd.extend(["-o", str(build / (mod + ".olean"))])
        proc = subprocess.run(cmd + [local.name], cwd=build, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        log = proc.stdout
        if proc.returncode != 0:
            raise RuntimeError(f"Lean failed: {mod}\n{log}")
        observed = {}
        for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
            observed[name] = sorted(x.strip() for x in axioms.split(",") if x.strip())
        for name in re.findall(r"'([^']+)' does not depend on any axioms", log):
            observed[name] = []
        expected = {n: sorted(v) for n, v in entry.get("axioms", {}).items()}
        if observed != expected or any(not set(v).issubset(standard) for v in observed.values()):
            raise RuntimeError(f"Axiom audit mismatch: {mod}\n{log}")
        for name, ax in observed.items():
            if name in all_observed and all_observed[name] != ax:
                raise RuntimeError(f"Inconsistent axiom audit: {name}")
            all_observed[name] = ax
        print(f"PASS {mod}")
    if len(all_observed) != manifest["named_statement_count"]:
        raise RuntimeError("Unexpected number of distinct audited declarations")
    print(f"PASS: {len(all_observed)} distinct axiom reports, standard axioms only.")
