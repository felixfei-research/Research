#!/usr/bin/env python3
"""Standalone sequential source replay, using trusted external dependencies."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
AUDIT = "FixedStateIndependentAudit.lean"
AUDIT_SHA = "2bf8fdc825fd8f120ab0116ceb187019c55a555f5a488e3e3b5505c8ba45fa7c"
MAIN = "FermionicRecovery/LiteralWholeSpaceFixedStatePureLift.lean"
THEOREM = "FermionicRecovery.literal_whole_space_spinless_fixed_state_pure_H1_lift"
DECLS = {
    THEOREM,
    "FermionicRecovery.literal_canonical_keep_lost_collision_convergence",
    "FermionicRecovery.literal_fixed_scale_physical_seeds_on_a_tail",
    "FermionicRecovery.literal_fixed_state_pure_H1_recovery_from_small_physical_tails",
    "FermionicReservoir.literal_localized_pure_spinless_reservoir",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inside(path, root):
    return path == root or root in path.parents


def git_read(checkout, git_env, *args):
    return subprocess.check_output(
        ["git", "--no-optional-locks", "-C", str(checkout), *args],
        env=git_env, text=True, timeout=30,
    ).strip()


def main():
    require(len(sys.argv) == 4, "usage: verify.py LEAN_EXECUTABLE BUILT_MATHLIB_CHECKOUT SCRATCH_PARENT")
    lean, mathlib, scratch = (Path(a).resolve(strict=True) for a in sys.argv[1:])
    require(scratch.is_dir(), "scratch parent must be an existing directory")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN", "GIT_"))}
    git_env = dict(env, GIT_OPTIONAL_LOCKS="0", GIT_CONFIG_NOSYSTEM="1",
                   GIT_CONFIG_GLOBAL=os.devnull, GIT_TERMINAL_PROMPT="0")
    outer = next((p for p in (ROOT, *ROOT.parents) if (p / ".git").exists()), ROOT)
    protected = [ROOT, outer, mathlib]
    source = ROOT / "src"
    rows = [line.split() for line in (ROOT / "SOURCE-ORDER.sha256").read_text().splitlines()]
    require(len(rows) == 131 and rows[-1][1] == MAIN, "incorrect science order")
    rows.append([AUDIT_SHA, AUDIT])
    names = [n for _, n in rows]
    require(len(set(names)) == 132, "duplicate source")
    require(not source.is_symlink() and not any(p.is_symlink() for p in source.rglob("*")),
            "unexpected symlink")
    require(set(names) == {p.relative_to(source).as_posix() for p in source.rglob("*") if p.is_file()},
            "incorrect source set")
    seen = set()
    all_modules = {n[:-5].replace("/", ".") for n in names}
    for sha, name in rows:
        require(re.fullmatch(r"(?:[A-Za-z0-9_]+/)*[A-Za-z0-9_]+\.lean", name), "invalid source name")
        q = source / name
        require(q.is_file() and digest(q) == sha, "source mismatch: " + name)
        imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", q.read_text(), re.M)
        require(all(i not in all_modules or i in seen for i in imports), "non-topological import: " + name)
        seen.add(name[:-5].replace("/", "."))

    lines = (ROOT / "DEPENDENCIES.tsv").read_text().splitlines()
    require(len(lines) == 10 and lines[0] == "package\tcommit", "incorrect dependency table")
    libs = []
    for line in lines[1:]:
        name, sha = line.split("\t")
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", name), "invalid dependency name")
        checkout = (mathlib if name == "mathlib" else mathlib / ".lake/packages" / name).resolve(strict=True)
        require(Path(git_read(checkout, git_env, "rev-parse", "--show-toplevel")).resolve(strict=True) == checkout,
                "wrong dependency root: " + name)
        require(git_read(checkout, git_env, "rev-parse", "HEAD") == sha, "wrong dependency revision: " + name)
        protected.append(checkout)
        lib = checkout / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib.resolve(strict=True))
        else:
            require(name == "Cli", "missing built library: " + name)
    require(not any(inside(scratch, p) for p in [*protected, *libs]), "unsafe scratch parent")
    objects = [Path(n).with_suffix(".olean") for n in names]
    require(not any((lib / obj).exists() for lib in libs for obj in objects),
            "external search roots contain project objects")

    with tempfile.TemporaryDirectory(prefix="garrigue-lean-replay-", dir=scratch) as td:
        work = Path(td).resolve(strict=True)
        require(not any(inside(work, p) for p in [*protected, *libs]), "unsafe resolved workspace")
        src = work / "src"
        obj = work / "objects"
        shutil.copytree(source, src)
        obj.mkdir()
        env.update(TMPDIR=str(work), TEMP=str(work), TMP=str(work),
                   LEAN_PATH=os.pathsep.join(map(str, [obj, *libs])))
        version = subprocess.check_output([str(lean), "--version"], cwd=work, env=env, text=True, timeout=30)
        require(re.search(r"Lean \(version 4\.24\.0,.*commit 797c613e", version), "wrong Lean version")
        for sha, name in rows:
            require(digest(src / name) == sha, "copied source mismatch: " + name)
            flags = [str(lean), "-j", "1", "-M", "4096", "-T", "800000", "--root=" + str(src)]
            path = (obj / name).with_suffix(".olean")
            if name != AUDIT:
                path.parent.mkdir(parents=True, exist_ok=True)
                flags.extend(["-o", str(path)])
            print("Checking " + name, flush=True)
            p = subprocess.run([*flags, name], cwd=src, env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=240)
            print(p.stdout, end="", flush=True)
            require(p.returncode == 0 and (name == AUDIT or path.is_file()), "Lean failed: " + name)
            require(not re.search(r"uses .sorry.|sorryAx", p.stdout), "placeholder found: " + name)
            if name == AUDIT:
                require(THEOREM in p.stdout and "Tendsto" in p.stdout, "endpoint statement missing")
                axioms = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", p.stdout, re.M)
                require(len(axioms) == 5 and {n for n, _ in axioms} == DECLS, "axiom report mismatch")
                require(all({v.strip() for v in values.split(",")} == AXIOMS for _, values in axioms),
                        "unexpected axioms")
    print("PASS: 131 science modules and one separate five-declaration audit")


if __name__ == "__main__":
    main()
