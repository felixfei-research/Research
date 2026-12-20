#!/usr/bin/env python3
"""Replay exact project sources using already built pinned public dependencies."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
AUDIT = "FBMIndependentAxiomReadback.lean"
AUDIT_SHA = "9d8a04834b91789415509c6ca1a23a231585f6467616bba290eda4564da24fbf"
MAIN = "FBMOriginalSharpPrefactor.lean"
THEOREM = "PositiveHurstFBM.continuousOrdinaryFBM_unitWall_sharp_of_molchan"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECLS = {
    "PositiveHurstFBM.actualOrdinaryUnitSurvival_sharp_of_molchan",
    "PositiveHurstFBM.referenceOrdinaryUnitSurvival_sharp_of_molchan",
    THEOREM,
}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_read(checkout, git_env, *args):
    command = ["git", "--no-optional-locks", "-C", str(checkout), *args]
    return subprocess.check_output(command, env=git_env, text=True)


def inside(path, root):
    return path == root or root in path.parents


def main():
    require(len(sys.argv) == 4, "usage: verify.py LEAN_EXECUTABLE BUILT_MATHLIB_PACKAGES SCRATCH_PARENT")
    lean = Path(sys.argv[1]).resolve(strict=True)
    packages = Path(sys.argv[2]).resolve(strict=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN"))}
    git_env = {k: value for k, value in os.environ.items() if not k.startswith("GIT_")}
    git_env.update(GIT_OPTIONAL_LOCKS="0", GIT_CONFIG_NOSYSTEM="1",
                   GIT_CONFIG_GLOBAL=os.devnull, GIT_TERMINAL_PROMPT="0")
    scratch = Path(sys.argv[3]).resolve(strict=True)
    require(scratch.is_dir(), "scratch parent must be an existing directory")
    # Check the enclosing source checkout, even when the supplement is a subdirectory.
    source_checkout = next((p for p in (ROOT, *ROOT.parents) if (p / ".git").exists()), ROOT)
    dependency_checkout = next((p for p in (packages, *packages.parents) if (p / ".git").exists()), packages)
    protected = [ROOT, source_checkout, packages, dependency_checkout]
    source = ROOT / "src"
    rows = [line.split() for line in (ROOT / "SOURCE-ORDER.sha256").read_text().splitlines()]
    require(len(rows) == 85 and rows[-1][1] == MAIN, "incorrect science source order")
    rows.append([AUDIT_SHA, AUDIT])
    names = [n for _, n in rows]
    require(len(set(names)) == 86 and set(names) == {x.name for x in source.iterdir()}, "incorrect source set")
    for sha, name in rows:
        require(re.fullmatch(r"[A-Za-z0-9_]+\.lean", name), f"invalid source name: {name}")
        q = source / name
        require(q.is_file() and not q.is_symlink() and digest(q) == sha, f"source mismatch: {name}")

    libs = []
    pins = (ROOT / "DEPENDENCIES.tsv").read_text().splitlines()
    require(pins[0] == "package\tcommit", "incorrect dependency header")
    for row in pins[1:]:
        name, sha = row.split("\t")
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name), "invalid dependency name")
        checkout = (packages / name).resolve(strict=True)
        require(checkout.is_dir(), f"missing dependency directory: {name}")
        top = Path(git_read(checkout, git_env, "rev-parse", "--show-toplevel").strip()).resolve(strict=True)
        require(top == checkout, f"wrong dependency checkout root: {name}")
        commit = git_read(checkout, git_env, "rev-parse", "HEAD").strip()
        require(commit == sha, f"wrong dependency revision: {name}")
        protected.append(checkout)
        lib = checkout / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib.resolve(strict=True))
        else:
            require(name == "Cli", f"missing built library: {name}")
    require(not any(inside(scratch, p) for p in [*protected, *libs]),
            "scratch parent must be outside the source and dependency checkouts")

    # Reject stale project objects in every external search root.
    project_objects = {Path(n).with_suffix(".olean").name for n in names}
    for lib in libs:
        require(not any((lib / x).exists() for x in project_objects), f"foreign project object in {lib}")

    with tempfile.TemporaryDirectory(prefix="fbm-lean-replay-", dir=scratch) as tmp:
        work = Path(tmp).resolve(strict=True)
        require(not any(inside(work, p) for p in [*protected, *libs]), "unsafe resolved workspace")
        env.update(TMPDIR=str(work), TEMP=str(work), TMP=str(work),
                   LEAN_PATH=os.pathsep.join(map(str, [work, *libs])))
        ver = subprocess.check_output([str(lean), "--version"], cwd=work, env=env, text=True)
        require(re.search(r"Lean \(version 4\.24\.0,.*commit 797c613e", ver), f"wrong Lean: {ver}")
        for sha, name in rows:
            dst = work / name
            shutil.copyfile(source / name, dst)
            require(digest(dst) == sha, f"copied source mismatch: {name}")
            print(f"Checking {name}", flush=True)
            run = subprocess.run(
                [str(lean), "-j", "1", "-M", "4096", "-o", dst.with_suffix(".olean").name, name],
                cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180,
            )
            print(run.stdout, end="", flush=True)
            require(run.returncode == 0 and dst.with_suffix(".olean").is_file(), f"Lean failed: {name}")
            require(not re.search(r"uses .sorry.|sorryAx", run.stdout), f"placeholder found: {name}")
            if name in (MAIN, AUDIT):
                require(THEOREM in run.stdout and "Tendsto" in run.stdout, f"main statement not printed: {name}")
                axioms = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", run.stdout, re.M)
                require(len(axioms) == 3 and {n for n, _ in axioms} == DECLS, f"missing axiom report: {name}")
                require(all({x.strip() for x in row.split(",")} == AXIOMS for _, row in axioms), f"unexpected axioms: {name}")
        print("PASS: 85 science modules and one separate three-declaration axiom diagnostic")


if __name__ == "__main__":
    main()
