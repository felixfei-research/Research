#!/usr/bin/env python3
"""Source-only admission and isolated replay for the finite-range 1D tagged FCLT.

This draft requires exact provider source input and (for a full replay) the pinned
precompiled official Lean/Mathlib union. The provider source replay is performed
in the same fresh isolated object directory before the 1D project sources.
"""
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
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def meta(path):
    b = path.read_bytes()
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}

def require(ok, error):
    if not ok:
        raise RuntimeError(error)

def module_path(name, ext):
    pieces = name.split(".")
    require(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", p) for p in pieces),
            f"Invalid module: {name}")
    return Path(*pieces[:-1], pieces[-1] + ext)

def find_source(root, name):
    local = root / module_path(name, ".lean")
    require(local.is_file(), f"Missing source {name} in selected root")
    return local

def imports(path):
    return [name for line in re.findall(r"^import\s+([^\n]+)", path.read_text(), re.M)
            for name in line.split()]

def stock_meta(stock):
    rows = {str(p.relative_to(stock)): meta(p) for p in stock.rglob("*") if p.is_file()}
    return {"artifacts":len(rows), "bytes":sum(x["bytes"] for x in rows.values()),
            "sha256":hashlib.sha256(json.dumps(rows,sort_keys=True,separators=(",",":")).encode()).hexdigest()}

def plan(provider_root):
    m = json.loads((ROOT / "replay-admission.json").read_text())
    records = {r["module"]:r for r in m["records"]}
    providers = m["providers"]
    require(len(records)==1081 and m["new_1d_modules"]==1080 and len(providers)==2343, "Wrong module count")
    require(not (records.keys() & providers.keys()), "Duplicate project/provider module")
    order = (ROOT / "source-order.txt").read_text().splitlines()
    require(order==list(records), "Author native source-order mismatch")
    require({p.stem for p in (ROOT).glob("*.lean")}==set(records), "Own source inventory mismatch")
    paths = {}
    for name, row in providers.items():
        paths[name] = find_source(provider_root,name)
        require(meta(paths[name])==row["source"], f"Provider source fingerprint mismatch: {name}")
    for name,row in records.items():
        paths[name] = find_source(ROOT,name)
        require(meta(paths[name])==row["source"], f"Project source fingerprint mismatch: {name}")
        require(row["returncode"]==0 and row["audits"], f"Missing native author audit: {name}")
        for _, ax in row["audits"]:
            require(set(a.strip() for a in ax.split(",") if a.strip())<=AXIOMS, f"Unexpected axiom: {name}")
    # True provider closure first, respecting source imports. Own source order
    # is already the admitted exact native topological order.
    external=set()
    seen=set()
    stack=set()
    provider_order=[]
    def dfs(name):
        if name in seen: return
        require(name not in stack,f"Import cycle: {name}")
        stack.add(name)
        for dep in imports(paths[name]):
            if dep in providers: dfs(dep)
            elif dep in records: raise RuntimeError(f"Provider imports 1D module {dep}")
            else: external.add(dep)
        stack.remove(name)
        seen.add(name);provider_order.append(name)
    for name in sorted(providers): dfs(name)
    for name in order:
        for dep in imports(paths[name]):
            if dep in paths: require(dep in seen, f"Unadmitted predecessor {dep} for {name}")
            else: external.add(dep)
        seen.add(name)
    require(seen==set(paths), "Source closure mismatch")
    return m,records,providers,paths,provider_order+order,external

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--provider-root",type=Path,required=True,help="Separately archived exact 2D provider source directory")
    parser.add_argument("--preflight",action="store_true",help="Verify source inventory and fingerprints without compilation")
    parser.add_argument("--stock",type=Path,help="Pinned precompiled official artifact union, verified by exact fingerprint")
    parser.add_argument("--lean",type=Path,help="Executable from the pinned Lean toolchain")
    parser.add_argument("--work",type=Path,help="New nonexistent work directory; default temporary")
    args=parser.parse_args()
    m,records,providers,paths,order,external=plan(args.provider_root.resolve())
    print(f"INPUT ADMISSION PASS: {len(records)} project sources; {len(providers)} provider sources; {len(external)} direct external imports.")
    if args.preflight: return
    require(args.stock and args.lean,"Full replay requires --stock and --lean")
    stock=args.stock.resolve();lean=args.lean.resolve()
    require(stock_meta(stock)==m["official_stock_union"],"Official artifact union fingerprint mismatch")
    version=subprocess.check_output([str(lean),"--version"],text=True)
    require(m["lean_commit"] in version,"Lean commit mismatch")
    prefix=Path(subprocess.check_output([str(lean),"--print-prefix"],text=True).strip())/"lib"/"lean"
    for dep in external:
        p=module_path(dep,".olean")
        require((stock/p).is_file() or (prefix/p).is_file(),f"Unknown stock import {dep}")
    if args.work:
        work=args.work.resolve();work.mkdir(exist_ok=False)
    else: work=Path(tempfile.mkdtemp(prefix="lean-asep-1d-replay."))
    src=work/"source";obj=work/"objects";logs=work/"logs"
    for p in [src,obj,logs]:p.mkdir()
    env=os.environ|{"LEAN_PATH":os.pathsep.join(map(str,[obj,stock]))}
    for name in order:
        s=src/module_path(name,".lean");o=obj/module_path(name,".olean");ii=obj/module_path(name,".ilean");log=logs/module_path(name,".log")
        for p in [s,o,ii,log]:p.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(paths[name],s)
        with log.open("wb") as f:
            rc=subprocess.call([str(lean),"-j1","-o",str(o),"-i",str(ii),str(s.relative_to(src))],cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT)
        require(rc==0,f"Lean failed {name}; see {log}")
        if name in records:
            r=records[name]
            aud=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",log.read_text())
            require(aud and all(set(a.strip() for a in ax.split(",") if a.strip())<=AXIOMS for _,ax in aud),
                    f"Recompiled project audit failed: {name}")
            require([d for d,_ in aud]==[d for d,_ in r["audits"]],f"Audit declaration inventory mismatch: {name}")
        print("RC0",name,flush=True)
    require(stock_meta(stock)==m["official_stock_union"],"Stock union changed during replay")
    print(f"FULL SOURCE REPLAY PASS: {len(order)} total module compilations; {len(records)} project modules including one old replay; workspace {work}",flush=True)
if __name__=="__main__":main()
