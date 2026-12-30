#!/usr/bin/env python3
"""Isolated source-ordered replay against built, pinned Lean/Mathlib packages."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN_REV = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
MATHLIB_REV = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob_digest(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def safe_path(name):
    p = Path(name)
    require(not p.is_absolute() and ".." not in p.parts and "." not in p.parts,
            f"Unsafe relative path {name}")
    return p


def module_path(name, extension):
    pieces = name.split(".")
    require(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", p) for p in pieces),
            f"Invalid module {name}")
    return Path(*pieces[:-1], pieces[-1] + extension)


def run_output(args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def inputs():
    inventory = {}
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        sha, name = line.split("  ", 1)
        require(name not in inventory, f"Duplicate checksum: {name}")
        inventory[name] = sha
        require(digest(ROOT / safe_path(name)) == sha, f"Input checksum mismatch: {name}")
    modules = (ROOT / "source-order.txt").read_text().splitlines()
    require(len(modules) == len(set(modules)) == 2354, "Wrong project module inventory")
    require(set(p.stem for p in ROOT.glob("*.lean")) == set(modules),
            "Project source inventory mismatch")
    ref = json.loads((ROOT / "stock-reference.json").read_text())
    spec_path = ROOT.parents[3] / safe_path(ref["path_from_repository_root"])
    require(digest(spec_path) == ref["sha256"] and blob_digest(spec_path) == ref["git_blob"], "Pinned shared stock reference mismatch")
    spec = json.loads(spec_path.read_text())
    base = ROOT.parents[3] / safe_path(spec["base_path_from_repository_root"])
    require(digest(base) == spec["base_sha256"] and blob_digest(base) == spec["base_git_blob"],
            "Shared pinned stock inventory mismatch")
    stock = json.loads(base.read_text())
    require(len(stock["modules"]) == 3312 and not (stock["modules"].keys() & spec["new_modules"].keys()),
            "Base/additional dependency inventory mismatch")
    stock["modules"].update(spec["new_modules"])
    require(stock["mathlib_revision"] == MATHLIB_REV and len(stock["modules"]) == 3339,
            "Stock inventory mismatch")
    extra = json.loads((ROOT / "fourier-stock-inventory.json").read_text())
    require(extra["mathlib_revision"] == MATHLIB_REV and len(extra["modules"]) == len(extra["source_order"]) == 5 and set(extra["modules"]) == set(extra["source_order"]), "Fourier stock inventory mismatch")
    require(not (stock["modules"].keys() & extra["modules"].keys()), "Duplicate pinned Fourier stock module")
    seen_stock = set(stock["modules"]) | set(stock["toolchain_modules"])
    for name in extra["source_order"]:
        entry = extra["modules"][name]
        require(entry["package"] == "mathlib" and all(dep in seen_stock for dep in entry["imports"]), f"Unordered Fourier stock dependency: {name}")
        seen_stock.add(name)
    stock["modules"].update(extra["modules"])
    require(len(stock["modules"]) == 3344, "Expanded stock count mismatch")
    brownian = json.loads((ROOT / "brownian-stock-inventory.json").read_text())
    require(brownian["mathlib_revision"] == MATHLIB_REV and len(brownian["modules"]) == len(brownian["source_order"]) == 30 and set(brownian["modules"]) == set(brownian["source_order"]), "Brownian stock inventory mismatch")
    require(not (stock["modules"].keys() & brownian["modules"].keys()), "Duplicate pinned Brownian source")
    for name in brownian["source_order"]:
        entry = brownian["modules"][name]
        require(entry["package"] == "mathlib" and all(dep in seen_stock for dep in entry["imports"]), f"Unordered Brownian stock dependency: {name}")
        seen_stock.add(name)
    stock["modules"].update(brownian["modules"])
    require(len(stock["modules"]) == 3374, "Expanded Brownian stock count mismatch")
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    require({p["name"]: p["rev"] for p in lock["packages"]} == stock["package_revisions"],
            "Package lock mismatch")
    seen = set(stock["modules"]) | set(stock["toolchain_modules"])
    shared = []
    for name in modules:
        rel = module_path(name, ".lean")
        require(str(rel) in inventory, f"Unpinned input: {name}")
        for dep in re.findall(r"^import\s+(\S+)", (ROOT / rel).read_text(), re.M):
            require(dep in seen, f"Unresolved or unordered import {dep} in {name}")
        seen.add(name)
    required = {
        "README.md", "native-source-replay.json",
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "source-order.txt",
        "stock-reference.json", "audited-declarations.tsv",
        "verification.json", "replay.py", "fourier-stock-inventory.json", "brownian-stock-inventory.json", "native-paper-fclt-scope.md", "native-infinite-fclt-scope.md"
    }
    require(required <= inventory.keys(), "Unpinned replay metadata")
    audits = [tuple(row.split("\t")) for row in (ROOT / "audited-declarations.tsv").read_text().splitlines()]
    require(len(audits) == 5250 and all(len(row) == 2 for row in audits), "Audit inventory mismatch")
    require(all(set(x.strip() for x in row[1].split(",") if x.strip()) <= AXIOMS for row in audits),
            "Unexpected axiom")
    native = json.loads((ROOT / "native-source-replay.json").read_text())
    require(list(native["records"]) == modules and native["audited_declarations"] == len(audits),
            "Native source order or audit count mismatch")
    for name in modules:
        require(native["records"][name]["source"]["sha256"] == inventory[name + ".lean"],
                f"Native source fingerprint mismatch: {name}")
    require([tuple(a) for m in modules for a in native["records"][m]["audits"]] == audits,
            "Native per-module audit mismatch")
    shared_audits = [tuple(a) for entry in shared for a in entry["audits"]]
    require(len(shared_audits) == 0 and all(set(x.strip() for x in a[1].split(",") if x.strip()) <= AXIOMS for a in shared_audits),
            "Shared audit mismatch")
    return modules, stock, audits, shared, shared_audits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true", help="check portable source and metadata inventory only")
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages",
                        help="already built pinned Lake package checkouts")
    parser.add_argument("--cache-overlay", type=Path, help="optional trusted built object/interface tree")
    parser.add_argument("--lean", default="lean", help="Lean executable or elan launcher")
    parser.add_argument("--memory", type=int, default=6144)
    parser.add_argument("--work-parent", type=Path, help="parent directory for fresh isolated replay")
    args = parser.parse_args()
    require(args.memory > 0, "Memory limit must be positive")
    modules, stock, expected_audits, shared, shared_audits = inputs()
    print("INPUT ADMISSION PASS: 2354 distinct project modules, 0 shared predecessors, 3374 pinned stock sources, 5250 new declarations.", flush=True)
    if args.preflight:
        print("Preflight only: package checkouts, cache objects, and compilation have not been checked.")
        return

    prefix = Path(run_output([args.lean, "--print-prefix"]))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = run_output([str(lean), "--version"])
    require("version 4.24.0" in version and LEAN_REV[:12] in version,
            f"Wrong Lean version: {version}")
    print(version, flush=True)
    for name in stock["toolchain_modules"]:
        require((prefix / "lib" / "lean" / module_path(name, ".olean")).is_file(),
                f"Missing toolchain module: {name}")
    packages = args.packages.resolve()
    for pkg, rev in stock["package_revisions"].items():
        require(run_output(["git", "-C", str(packages / pkg), "rev-parse", "HEAD"]) == rev,
                f"Wrong pinned package revision: {pkg}")
    for name, spec in stock["modules"].items():
        source = packages / spec["package"] / module_path(name, ".lean")
        require(digest(source) == spec["source_sha256"] and blob_digest(source) == spec["source_git_blob"],
                f"Pinned dependency source mismatch: {name}")
    for name, spec in stock.get("mathlib_widget_source_assets", {}).items():
        source = packages / "mathlib" / safe_path(name)
        require(digest(source) == spec["sha256"] and blob_digest(source) == spec["git_blob"],
                f"Pinned widget source mismatch: {name}")
    print("Pinned dependency source fingerprints verified.", flush=True)

    work = Path(tempfile.mkdtemp(prefix="asep-two-pin-row-trace-replay-", dir=args.work_parent))
    src, obj, logdir, cache = (work / x for x in ("source", "objects", "logs", "stock"))
    for folder in (src, obj, logdir, cache):
        folder.mkdir()
    # Use only existing trusted cache objects; never run package update/build or mutate shared caches.
    for name, spec in stock["modules"].items():
        srcbase = args.cache_overlay.resolve() if args.cache_overlay else packages / spec["package"] / ".lake" / "build" / "lib" / "lean"
        for extension in (".olean", ".ilean"):
            rel = module_path(name, extension)
            origin, dest = srcbase / rel, cache / rel
            require(origin.is_file() and origin.stat().st_size > 0, f"Missing built stock artifact: {origin}")
            dest.parent.mkdir(parents=True, exist_ok=True)
            try:
                dest.symlink_to(origin.resolve())
            except OSError:
                shutil.copyfile(origin, dest)
    for name in modules:
        rel = module_path(name, ".lean")
        shutil.copyfile(ROOT / rel, src / rel)
    for entry in shared:
        rel = module_path(entry["module"], ".lean")
        shutil.copyfile(ROOT.parents[3] / safe_path(entry["path_from_repository_root"]), src / rel)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(obj), str(cache)]))
    env.pop("LEAN_SRC_PATH", None)
    audits = []
    for name in [x["module"] for x in shared] + modules:
        rel = module_path(name, ".lean")
        o, i = obj / module_path(name, ".olean"), obj / module_path(name, ".ilean")
        log = logdir / (name + ".log")
        with log.open("w") as output:
            proc = subprocess.run([str(lean), f"-M{args.memory}", "-j1", "-o", str(o), "-i", str(i), str(rel)],
                                  cwd=src, env=env, stdout=output, stderr=subprocess.STDOUT)
        output = log.read_text()
        require(proc.returncode == 0 and "error:" not in output and "sorryAx" not in output,
                f"Compile failed: {log}")
        require(o.is_file() and i.is_file(), f"Missing Lean outputs: {name}")
        audits.extend((n, ", ".join(a.strip() for a in v.split(","))) for n,v in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output.replace(" does not depend on any axioms", " depends on axioms: []")))
        print(f"PASS {name}", flush=True)
    require(audits == shared_audits + expected_audits, "Kernel audit output mismatch")
    print(f"FULL LEAN REPLAY PASS: {len(modules)} new modules + {len(shared)} shared modules, {len(expected_audits)} new and {len(shared_audits)} shared audits, work directory {work}")


if __name__ == "__main__":
    main()
