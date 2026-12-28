#!/usr/bin/env python3
"""Isolated source-ordered Lean replay using a pinned Mathlib checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
SHARED_ROOT = ROOT.parent
LEAN_REV = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
MATHLIB_REV = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def safe_relative(s):
    p = Path(s)
    require(not p.is_absolute() and ".." not in p.parts, f"Invalid path {s}")
    return p


def run_output(cmd, cwd):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()


def check_input_hashes():
    inventory = {}
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        sha, name = line.split("  ", 1)
        require(name not in inventory, f"Duplicate input {name}")
        inventory[name] = sha
        require(digest(ROOT / safe_relative(name)) == sha, f"Input SHA256 mismatch: {name}")
    require(set(p.name for p in ROOT.glob("*.lean")) <= inventory.keys(), "Unpinned source")
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "source-order.txt",
                 "stock-sources.json", "audited-declarations.tsv", "verification.json", "replay.py",
                 "shared-sources.tsv"):
        require(name in inventory, f"Unpinned replay input {name}")


def module_rel(name, ext):
    require(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", name), f"Invalid module {name}")
    return Path(*name.split(".")).with_suffix(ext)


def make_order(records, toolchain):
    visiting, done, order = set(), set(), []

    def visit(m):
        if m in done or m in toolchain:
            return
        require(m in records, f"Unresolved dependency {m}")
        require(m not in visiting, f"Cycle at {m}")
        visiting.add(m)
        for dep in records[m][2]:
            visit(dep)
        visiting.remove(m)
        done.add(m)
        order.append(m)

    for m in sorted(records):
        visit(m)
    return order


def link_or_copy(src, dst):
    dst.parent.mkdir(parents=True, exist_ok=True)
    try:
        dst.symlink_to(src.resolve())
    except OSError:
        shutil.copy2(src, dst)


def compile_module(lean, name, source_dir, object_dir, log_dir, env, memory):
    rel = module_rel(name, ".lean")
    o = object_dir / module_rel(name, ".olean")
    i = object_dir / module_rel(name, ".ilean")
    o.parent.mkdir(parents=True, exist_ok=True)
    log = log_dir / f"{name}.log"
    with log.open("w") as out:
        result = subprocess.run([str(lean), f"-M{memory}", "-j1", "-o", str(o),
                                 "-i", str(i), str(rel)], cwd=source_dir,
                                env=env, stdout=out, stderr=subprocess.STDOUT)
    if result.returncode != 0:
        print(log.read_text(errors="replace"), file=sys.stderr)
        raise RuntimeError(f"Lean failed on {name}; see {log}")
    require(o.is_file() and o.stat().st_size > 0, f"No object for {name}")
    require(i.is_file() and i.stat().st_size > 0, f"No interface for {name}")
    return log


def admit_project(records, toolchain):
    project_order = (ROOT / "source-order.txt").read_text().splitlines()
    require(len(project_order) == len(set(project_order)) == 273, "Unexpected source order")
    shared = {}
    shared_dirs = {"lean": 0, "lean-tagged-fourier": 0, "lean-hardy-force": 0, "lean-direct-raw-core": 0, "lean-free-kinetic-coulomb": 0, "lean-cartesian-coulomb": 0, "lean-fermionic-coulomb": 0, "lean-ionic-escape": 0, "lean-scaled-tagged-equation": 0, "lean-ionic-bochner-graph": 0, "lean-projected-tagged-equation": 0, "lean-local-physical-force": 0, "lean-physical-density-comparison": 0, "lean-hydrogen-model-comparison": 0, "lean-ivrii-raw-tf-comparison": 0, "lean-ivrii-tf-minimizer-comparison": 0, "lean-ivrii-tf-variational-comparison": 0}
    for line in (ROOT / "shared-sources.tsv").read_text().splitlines():
        relative, sha = line.split("\t")
        path = safe_relative(relative)
        require(len(path.parts) == 2 and path.parts[0] in shared_dirs
                and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*\.lean", path.name),
                f"Invalid shared source {relative}")
        name = path.name
        require(name not in shared, f"Repeated shared source {name}")
        require(digest(SHARED_ROOT / path) == sha, f"Shared source SHA256 mismatch: {relative}")
        shared[name] = SHARED_ROOT / path
        shared_dirs[path.parts[0]] += 1
    require(shared_dirs == {"lean": 4, "lean-tagged-fourier": 15, "lean-hardy-force": 13, "lean-direct-raw-core": 21, "lean-free-kinetic-coulomb": 17, "lean-cartesian-coulomb": 19, "lean-fermionic-coulomb": 8, "lean-ionic-escape": 19, "lean-scaled-tagged-equation": 10, "lean-ionic-bochner-graph": 13, "lean-projected-tagged-equation": 16, "lean-local-physical-force": 33, "lean-physical-density-comparison": 18, "lean-hydrogen-model-comparison": 15, "lean-ivrii-raw-tf-comparison": 22, "lean-ivrii-tf-minimizer-comparison": 8, "lean-ivrii-tf-variational-comparison": 8},
            "Expected the exact 259 previously published modules")
    local = {p.name for p in ROOT.glob("*.lean")}
    require(len(local) == 14 and not (local & shared.keys()), "Unexpected local sources")
    require({m + ".lean" for m in project_order} == local | shared.keys(),
            "Source order differs from module set")
    expected = []
    for line in (ROOT / "audited-declarations.tsv").read_text().splitlines():
        module, decl, axioms = line.split("\t")
        expected.append((module, decl, frozenset(a for a in axioms.split(",") if a)))
    require(len(expected) == len({d for _, d, _ in expected}) == 650,
            "Expected 650 distinct audited declarations")
    known = set(records) | set(toolchain)
    for name in project_order:
        rel = module_rel(name, ".lean")
        source = shared.get(str(rel), ROOT / rel)
        for line in re.findall(r"^import[ \t]+([^\n]+)", source.read_text(), re.M):
            for dep in line.split("--", 1)[0].split():
                require(dep in known, f"Unavailable or forward project import: {name} -> {dep}")
        known.add(name)
    return project_order, shared, expected

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages",
                        help="pinned Lake package checkouts (read-only)")
    parser.add_argument("--cache-overlay", type=Path,
                        help="optional trusted cache object tree instead of the Lake package caches")
    parser.add_argument("--source-only-stock", action="store_true",
                        help="build every package dependency from its pinned source")
    parser.add_argument("--lean", default="lean", help="Lean executable or elan launcher")
    parser.add_argument("--memory", default=6144, type=int, help="per-process Lean memory limit (MB)")
    parser.add_argument("--work-parent", type=Path,
                        help="parent directory for the fresh replay workspace (defaults to system temp)")
    parser.add_argument("--preflight", action="store_true",
                        help="check pinned input files, 273 project sources, import order and audit inventory without compilation")
    args = parser.parse_args()
    require(args.memory > 0, "Memory limit must be positive")
    check_input_hashes()
    stock = json.loads((ROOT / "stock-sources.json").read_text())
    records = stock["modules"]
    toolchain = set(stock["toolchain_modules"])
    revisions = stock["package_revisions"]
    rebuild = set(stock["rebuild_stock"])
    require(revisions.get("mathlib") == MATHLIB_REV, "Mathlib pin mismatch")
    require(len(records) == 2633 and len(rebuild) == 16, "Unexpected dependency inventory")
    require(rebuild <= records.keys(), "Unlisted rebuild module")
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    require({x["name"]: x["rev"] for x in lock["packages"]} == revisions,
            "Lake lockfile differs from the dependency inventory")
    prefix = Path(run_output([args.lean, "--print-prefix"], ROOT))
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    version = run_output([str(lean), "--version"], ROOT)
    require("version 4.24.0" in version and LEAN_REV[:12] in version,
            f"Wrong Lean version/commit: {version}")
    print(version, flush=True)
    for module in toolchain:
        require((prefix / "lib" / "lean" / module_rel(module, ".olean")).is_file(),
                f"Missing toolchain module: {module}")
    project_order, shared, expected = admit_project(records, toolchain)
    print(f"Project source admission PASS: {len(project_order)} modules, {len(shared)} exact shared sources, {len(expected)} named audit entries.", flush=True)
    if args.preflight:
        print("Preflight PASS; no Lean project or stock module compilation requested.", flush=True)
        return
    packages = args.packages.resolve()
    for package, rev in revisions.items():
        actual = run_output(["git", "-C", str(packages / package), "rev-parse", "HEAD"], ROOT)
        require(actual == rev, f"Package revision mismatch: {package}")
    order = make_order(records, toolchain)
    for name in order:
        package, sha, _ = records[name]
        source = packages / package / module_rel(name, ".lean")
        require(digest(source) == sha, f"Pinned dependency source mismatch: {name}")
    print(f"Verified source fingerprints: {len(order)} package modules.", flush=True)

    work = Path(tempfile.mkdtemp(prefix="scott-ivrii-tf-conditional-existence-replay-", dir=args.work_parent))
    stock_src, stock_obj, stock_logs = (work / x for x in ("stock-source", "stock", "stock-logs"))
    src, obj, logs = (work / x for x in ("source", "objects", "logs"))
    for p in (stock_src, stock_obj, stock_logs, src, obj, logs):
        p.mkdir()
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_PATH"] = str(stock_obj)
    built = []
    cached = 0
    for name in order:
        package, _, _ = records[name]
        cache = (args.cache_overlay.resolve() if args.cache_overlay is not None
                 else packages / package / ".lake" / "build" / "lib" / "lean")
        exts = (".olean", ".ilean")
        objects = [cache / module_rel(name, ext) for ext in exts]
        if (not args.source_only_stock and name not in rebuild
                and all(x.is_file() and x.stat().st_size > 0 for x in objects)):
            for ext, path in zip(exts, objects):
                link_or_copy(path, stock_obj / module_rel(name, ext))
            cached += 1
            continue
        rel = module_rel(name, ".lean")
        target = stock_src / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(packages / package / rel, target)
        compile_module(lean, name, stock_src, stock_obj, stock_logs, env, args.memory)
        built.append(name)
        print(f"Stock source replay PASS: {name}", flush=True)
    print(f"Stock closure: {cached} cached, {len(built)} source-built.", flush=True)

    for name in project_order:
        rel = module_rel(name, ".lean")
        shutil.copy2(shared.get(str(rel), ROOT / rel), src / rel)
    env["LEAN_PATH"] = os.pathsep.join([str(obj), str(stock_obj)])
    actual = []
    for name in project_order:
        log = compile_module(lean, name, src, obj, logs, env, args.memory)
        payload = log.read_text()
        require("sorryAx" not in payload and "declaration uses 'sorry'" not in payload,
                f"Untrusted declaration in {name}")
        for decl, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", payload):
            axioms = frozenset(a.strip() for a in axioms.split(",") if a.strip())
            require(axioms <= AXIOMS, f"Unexpected axioms: {decl} {axioms}")
            actual.append((name, decl, axioms))
        print(f"Project replay PASS: {name}", flush=True)
    require(actual == expected, "Actual audit list differs from committed audited declarations")
    result = {"project_modules_passed": len(project_order), "distinct_audits": len(actual),
              "standard_axioms": sorted(AXIOMS), "lean_version": version,
              "mathlib_revision": MATHLIB_REV, "stock_sources_verified": len(order),
              "stock_artifacts_available": 2 * len(order),
              "stock_source_built_modules": built, "cached_stock_modules": cached}
    (work / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2), flush=True)
    print(f"PASS: complete native replay in {work}", flush=True)


if __name__ == "__main__":
    main()
