#!/usr/bin/env bash
set -euo pipefail
base="$(cd -- "$(dirname -- "$0")" && pwd)"
usage='Usage: verify.sh PREPARED_PACKAGES'
[[ $# == 1 ]] || { echo "$usage" >&2; exit 2; }
packages="$(cd -- "$1" && pwd)"
lean_bin="${LEAN_BIN:-lean}"
[[ "$("$lean_bin" --githash)" == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
python3 - "$base" "$work" "$packages" <<'PY'
import hashlib,pathlib,re,subprocess,sys
base,work,packages=map(pathlib.Path,sys.argv[1:])
providers={
    "control":base.parent/"lean-deterministic-control",
    "auxiliary":base.parent/"lean-genuine-auxiliary-limit",
    "repair":base.parent/"lean-genuine-repair",
    "online":base.parent/"lean-genuine-online-convergence",
    "here":base/"src",
}
def check(path,sha):
    got=hashlib.sha256(path.read_bytes()).hexdigest()
    if got!=sha: raise SystemExit(f"manifest mismatch: {path.name}")
for ln in (base/"KIT-SHA256.txt").read_text().splitlines():
    sha,name=ln.split("  ",1)
    check(base/name,sha)
libs=[]
for line in (base/"DEPS-PINS.txt").read_text().splitlines():
    pkg,pin=line.split()
    root=packages/pkg
    def git(*args):
        return subprocess.check_output(["git","-C",str(root),*args],text=True).strip()
    if git("rev-parse","HEAD")!=pin or git("status","--porcelain","--untracked-files=no"):
        raise SystemExit(f"incorrect pinned source or tracked modifications: {pkg}")
    ll=root/".lake/build/lib/lean"
    if ll.is_dir(): libs.append(ll)
for ext in (base/"DEPS-IMPORTS.txt").read_text().splitlines():
    rel=pathlib.Path(*ext.split(".")).with_suffix(".olean")
    if not any((ll/rel).is_file() for ll in libs):
        raise SystemExit(f"missing external .olean: {ext}")
seen=set()
local_expected=set()
for row in (base/"BuildPlan.tsv").read_text().splitlines():
    provider,file,blob,sha=row.split("\t")
    if file in seen or not re.fullmatch(r"AAB[A-Za-z0-9_]+\.lean",file):
        raise SystemExit(f"invalid/duplicate manifest file: {file}")
    source=providers[provider]/file
    if provider=="here": local_expected.add(file)
    content=source.read_bytes()
    if (hashlib.sha1(f"blob {len(content)}\0".encode()+content).hexdigest()!=blob or
        hashlib.sha256(content).hexdigest()!=sha):
        raise SystemExit(f"incorrect approved bytes: {provider}/{file}")
    for line in content.decode().splitlines():
        if line.startswith("import "):
            for x in line.split()[1:]:
                if x.startswith("AAB") and x+".lean" not in seen:
                    raise SystemExit(f"unresolved or misordered local import {x} from {file}")
    (work/file).write_bytes(content)
    seen.add(file)
if {x.name for x in providers["here"].glob("*.lean")} != local_expected:
    raise SystemExit("unlisted or missing source under src/")
(work/"Audit.lean").write_bytes((base/"Audit.lean").read_bytes())
(work/"lean_path.txt").write_text(":".join(map(str,[work,*libs])))
PY
[[ "${PREFLIGHT_ONLY:-0}" != 1 ]] || exit 0
export LEAN_PATH="$(<"$work/lean_path.txt")"
while IFS=$'\t' read -r provider file blob sha; do
  (cd -- "$work"; "$lean_bin" -j1 -s65536 -o "${file%.lean}.olean" "$file")
done < "$base/BuildPlan.tsv"
(cd -- "$work"; "$lean_bin" -j1 -s65536 Audit.lean) | tee "$work/audit.log"
python3 - "$base/AUDIT.txt" "$work/audit.log" <<'PY'
import pathlib,re,sys
targets=pathlib.Path(sys.argv[1]).read_text().splitlines()
got=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",pathlib.Path(sys.argv[2]).read_text())
std={'propext','Classical.choice','Quot.sound'}
if sorted(name for name,_ in got)!=sorted(targets) or any(set(map(str.strip,axioms.split(",")))!=std for _,axioms in got):
    raise SystemExit("unexpected axiom dependency or incomplete endpoint audit")
PY
