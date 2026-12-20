#!/usr/bin/env python3
"""Materialize exact Lean provider sources from a locally checked, public Mathlib revision.

No method here fetches dependencies, builds Lean, or changes the Mathlib checkout.
"""
from hashlib import sha256
import argparse
import json
from pathlib import Path
import re
import subprocess


PACKAGE = Path(__file__).resolve().parents[1]
DIGESTS = PACKAGE / "REPLICATION_MANIFEST.json"


def fail(message):
    raise SystemExit(message)


def below(root, rel):
    p = Path(rel)
    if p.is_absolute() or not p.parts or ".." in p.parts:
        fail("Non-relative manifest path: " + rel)
    target = root / p
    # Do not read or write through symlinks, including in intermediate components.
    candidate = target
    while candidate != root:
        if candidate.is_symlink():
            fail("Unexpected symlink: " + rel)
        candidate = candidate.parent
    return target


def check(data, expected, name):
    if sha256(data).hexdigest() != expected:
        fail("SHA-256 mismatch: " + name)
    return data


def git_text(root, *args):
    return subprocess.check_output(
        ["git", "-C", str(root), *args], text=True
    ).strip()


def material(orig, spec):
    if "proof_template" in spec:
        tem = below(PACKAGE, spec["proof_template"]).read_bytes()
        check(tem, spec["template_sha256"], spec["proof_template"])
        text = tem.decode("utf-8")
        backing = orig.decode("utf-8")
        for label, marker in spec["extractions"]:
            matches = re.findall(
                r"^theorem " + re.escape(label) + r" \([^\n]* := by\n(.*?)\n\n",
                backing,
                re.M | re.S,
            )
            if len(matches) != 1 or text.count(marker) != 1:
                fail("Ambiguous trig proof extraction: " + label)
            text = text.replace(marker, matches[0])
        return text.encode("utf-8")
    for old, new in spec["import_rewrites"]:
        old_line = ("import " + old + "\n").encode("utf-8")
        new_line = ("import " + new + "\n").encode("utf-8")
        if orig.count(old_line) != 1:
            fail("Ambiguous import substitution: " + old)
        orig = orig.replace(old_line, new_line)
    return orig


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="path to exact local Mathlib checkout")
    parser.add_argument("--check-only", action="store_true",
                        help="validate inputs and proposed bytes without writing files")
    args = parser.parse_args()
    mathlib = args.mathlib.resolve(strict=True)
    manifest = json.loads(DIGESTS.read_text(encoding="utf-8"))
    if Path(git_text(mathlib, "rev-parse", "--show-toplevel")).resolve() != mathlib:
        fail("The supplied directory must be the root of the Mathlib checkout.")
    if git_text(mathlib, "rev-parse", "HEAD") != manifest["mathlib_revision"]:
        fail("Unexpected Mathlib checkout revision.")
    if (below(mathlib, "lean-toolchain").read_text(encoding="utf-8").strip()
            != manifest["toolchain"]):
        fail("Unexpected Mathlib Lean toolchain.")
    check(below(mathlib, "lake-manifest.json").read_bytes(),
          manifest["mathlib_manifest_sha256"], "Mathlib lake-manifest.json")
    check(below(mathlib, "LICENSE").read_bytes(),
          manifest["mathlib_license_sha256"], "upstream Apache license")
    check(below(PACKAGE, "LICENSE-Mathlib-Apache-2.0").read_bytes(),
          manifest["mathlib_license_sha256"], "included Apache license")

    generated = {}
    for rel, spec in manifest["reconstructed_from_public_mathlib"].items():
        if not rel.startswith("FermionicReservoir/") or not rel.endswith(".lean"):
            fail("Non-Lean output: " + rel)
        src = spec["upstream"]
        if not src.startswith("Mathlib/") or not src.endswith(".lean"):
            fail("Non-Mathlib input: " + src)
        origin = check(below(mathlib, src).read_bytes(), spec["upstream_sha256"], src)
        generated[rel] = check(material(origin, spec), spec["expected_sha256"], rel)

    pending = {}
    declared = {}
    for item in manifest["sources_in_dependency_order"]:
        rel = item["path"]
        if rel in declared:
            fail("Duplicate source entry: " + rel)
        declared[rel] = item["sha256"]
        dest = below(PACKAGE, rel)
        if dest.exists():
            check(dest.read_bytes(), item["sha256"], rel)
        elif rel in generated:
            pending[rel] = generated[rel]
        else:
            fail("Missing included Lean source: " + rel)
    checksum_text = "".join(digest + "  " + rel + "\n" for rel, digest in declared.items())
    if (PACKAGE / "SOURCES.sha256").read_text(encoding="utf-8") != checksum_text:
        fail("Source checksum manifests disagree.")
    if any(rel not in declared or sha256(data).hexdigest() != declared[rel]
           for rel, data in generated.items()):
        fail("Reconstructed source list is inconsistent.")
    if not args.check_only:
        for rel, data in pending.items():
            dest = below(PACKAGE, rel)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as out:
                out.write(data)
    mode = "checked without writing" if args.check_only else "present and checked"
    print(f"{len(declared)} source digests {mode}; {len(generated)} reproducible Mathlib providers.")


if __name__ == "__main__":
    main()
