#!/usr/bin/env python3
"""Verify the standalone three-qubit Lean supplement without rewriting source."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / "StatementAudit.lean"
SAFE_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PROOF_ESCAPE = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|axiom|opaque|extern|implemented_by|unsafe)\b")

def check_sources(read_bytes, rows):
    tracked = {}
    for row in rows.splitlines():
        digest, path = row.split(" ", 1)
        if not re.fullmatch(r"[0-9a-f]{64}", digest) or path in tracked:
            raise ValueError(f"malformed/duplicate hash row: {row}")
        if path.startswith("/") or ".." in Path(path).parts:
            raise ValueError(f"unsafe manifest entry: {path}")
        data = read_bytes(path)
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"SHA-256 mismatch: {path}")
        tracked[path] = data
    config = tomllib.loads(tracked["lakefile.toml"].decode())
    lock = json.loads(tracked["lake-manifest.json"])
    if lock.get("name") != config.get("name"):
        raise ValueError("Lake manifest and package names differ")
    (target,) = [lib for lib in config["lean_lib"] if lib["name"] == "ChenDokovicMultipartiteSupplement"]
    if config["defaultTargets"] != ["ChenDokovicMultipartiteSupplement"]:
        raise ValueError("unexpected default target")
    lean_paths = {f'{name}.lean' for name in target["roots"]}
    if lean_paths != {k for k in tracked if k.endswith(".lean")}:
        raise ValueError("target roots must exactly equal the hashed Lean files")
    reached = set()
    def visit(path):
        if path in reached:
            return
        reached.add(path)
        source = tracked[path].decode()
        for name in re.findall(r"(?m)^import (ThreeQubitStrictPPT24)\s*$", source):
            sub = f"{name}.lean"
            if sub not in lean_paths:
                raise ValueError(f"untracked Lean import: {sub}")
            visit(sub)
    visit("StatementAudit.lean")
    if reached != lean_paths:
        raise ValueError("unused Lean file in supposed transitive packet")
    for path in sorted(lean_paths):
        source = tracked[path].decode()
        # Remove Lean comments for the static smoke scan. Kernel axiom output is the authority.
        source = strip_comments(source)
        if m := PROOF_ESCAPE.search(source):
            raise ValueError(f"proof escape {m.group()} in {path}")
    return tracked

def strip_comments(source):
    result = []
    level = 0
    for line in source.splitlines():
        i = 0
        while i < len(line):
            if line[i:i+2] == "/-":
                level += 1
                i += 2
            elif level and line[i:i+2] == "-/":
                level -= 1
                i += 2
            elif not level and line[i:i+2] == "--":
                break
            elif not level:
                result.append(line[i])
                i += 1
            else:
                i += 1
        result.append("\n")
    if level:
        raise ValueError("unclosed Lean comment in packet")
    return "".join(result)

ENV = {k: v for k, v in os.environ.items() if k not in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_OPTS"}}

def run(*args, cwd=ROOT, capture=False):
    p = subprocess.run(args, cwd=cwd, env=ENV, text=True,
                       stdout=subprocess.PIPE if capture else None,
                       stderr=subprocess.STDOUT if capture else None, check=False)
    if p.returncode:
        if capture:
            print(p.stdout, end="", file=sys.stderr)
        raise ValueError(f"exit {p.returncode}: {' '.join(args)}")
    return p.stdout

def read_exact(path):
    f = ROOT / path
    if f.is_symlink() or not f.is_file():
        raise ValueError(f"not a regular tracked input: {path}")
    return f.read_bytes()

def check_dependencies(tracked):
    lock = json.loads(tracked["lake-manifest.json"])
    for p in lock["packages"]:
        path = ROOT / lock["packagesDir"] / p["name"]
        if not (path / ".git").exists():
            raise ValueError(f"missing locked Lake dependency: {p['name']}")
        rev = run("git", "rev-parse", "HEAD", cwd=path, capture=True).strip()
        if rev != p["rev"]:
            raise ValueError(f"dependency revision mismatch: {p['name']} ({rev})")
        run("git", "diff", "--quiet", "HEAD", "--", cwd=path)
        print(f"dependency {p['name']} {rev}")

def check_axioms(output, audit_source):
    expected = set(re.findall(r"(?m)^#print axioms (ChenDokovic\.\w+)$", audit_source))
    if len(expected) != 12 or "ChenDokovic.noFiniteWeakPolynomialConjunction_threeQubitStrictPPT24" not in expected:
        raise ValueError("unexpected scope of mandatory theorem audit")
    seen = {}
    for m in re.finditer(r"'(ChenDokovic\.\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output):
        n = m[1]
        if n not in expected or n in seen:
            raise ValueError(f"unexpected/duplicate theorem audit: {n}")
        axioms = {s.strip() for s in (m[2] or "").split(",") if s.strip()}
        if not axioms <= SAFE_AXIOMS:
            raise ValueError(f"nonstandard kernel axioms for {n}: {sorted(axioms)}")
        seen[n] = axioms
    if set(seen) != expected:
        raise ValueError(f"missing theorem audits: {sorted(expected - set(seen))}")

def main():
    if sys.argv[1:] not in ([], ["--manifest-only"]):
        raise ValueError("usage: python3 verify.py [--manifest-only]")
    manifest = ROOT / "sources.sha256"
    initial = manifest.read_text()
    tracked = check_sources(read_exact, initial)
    print(f"verified {len(tracked)} exact source/config hashes and import graph", flush=True)
    if sys.argv[1:] == ["--manifest-only"]:
        return
    build = ROOT / ".lake" / "build"
    if build.exists() and any(build.rglob("ThreeQubitStrictPPT24.olean")):
        raise ValueError("use a fresh local checkout: existing three-qubit build outputs")
    actual = run("lake", "--version", capture=True)
    if "Lean version 4.24.0" not in actual:
        raise ValueError(f"wrong toolchain: {actual.strip()}")
    print(actual, end="")
    check_dependencies(tracked)
    run("lake", "--rehash", "build", "ChenDokovicMultipartiteSupplement")
    audited = run("lake", "env", "lean", str(AUDIT.relative_to(ROOT)), capture=True)
    print(audited, end="")
    check_axioms(audited, tracked[str(AUDIT.relative_to(ROOT))].decode())
    if manifest.read_text() != initial or check_sources(read_exact, initial) != tracked:
        raise ValueError("pinned inputs changed during the replay")
    check_dependencies(tracked)
    print("PASS: exact three-qubit target and twelve standard-only axiom audits")

if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as e:
        sys.exit(str(e))
