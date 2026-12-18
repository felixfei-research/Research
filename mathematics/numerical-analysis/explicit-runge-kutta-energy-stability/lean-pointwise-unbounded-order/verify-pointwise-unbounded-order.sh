#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
baseline="$(cd "$here/../lean-uniform-certificate" && pwd)"
deps="$(cd "${1:-$baseline/.lake/packages}" && pwd)"
leanbin="${LEAN_BIN:-lean}"
leanbin="$(command -v "$leanbin")"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
inputs() {
  test "$("$leanbin" --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
  test "$(git hash-object "$baseline/lean-toolchain")" = c00a53503cc3cc776c290056ed21ce7e5d80b083
  test "$(git hash-object "$baseline/lake-manifest.json")" = 1efb3afad8b97dbb9416efb428b59be8ec1f9aa8


  test "$(git hash-object "$here/RKPartAActualUnboundedOrder.lean")" = da9fe9e216dccad4b966aecfb271d441221f4dd5
  python3 - "$baseline/lake-manifest.json" "$deps" <<'PY'
import json, pathlib, subprocess, sys
lock, root = map(pathlib.Path, sys.argv[1:])
paths = []
for p in json.loads(lock.read_text())["packages"]:
    checkout = root / p["name"]
    git = lambda *args: subprocess.run(["git", "-C", str(checkout), *args],
                                       text=True, capture_output=True, check=True).stdout.strip()
    if git("rev-parse", "HEAD") != p["rev"] or git("status", "--porcelain", "--untracked-files=all"):
        raise SystemExit("dependency revision or tracked source mismatch: " + p["name"])
    lib = checkout / ".lake" / "build" / "lib" / "lean"
    if not lib.is_dir():
        raise SystemExit("prepared official Lean dependency cache missing: " + p["name"])
    paths.append(str(lib))
print(":".join(paths))
PY
}
paths="$(inputs)"
export LEAN_PATH="$tmp:$paths"
cd "$tmp"
cp "$here/RKPartAActualUnboundedOrder.lean" .
"$leanbin" -j1 RKPartAActualUnboundedOrder.lean >check.log 2>&1 || { cat check.log >&2; exit 1; }
test "$(git hash-object RKPartAActualUnboundedOrder.lean)" = da9fe9e216dccad4b966aecfb271d441221f4dd5
test "$(inputs)" = "$paths"
audit_log() {
  python3 - "$1" "$2" <<'PY'
import pathlib, re, sys
path, name = sys.argv[1:]
log = pathlib.Path(path).read_text()
prefix = r"(?m)^[ \t]*'" + re.escape(name) + r"'\s+depends\s+on\s+axioms\s*:"
matches = list(re.finditer(prefix, log))
expected = ["propext", "Classical.choice", "Quot.sound"]
body = re.match(r"\s*\[([^\[\]]*)\][ \t]*(?=\r?\n|\Z)", log[matches[0].end():]) if len(matches) == 1 else None
if "sorryAx" in log or not body or [item.strip() for item in body.group(1).split(",")] != expected:
    print(f"{path}: expected exactly one standard axiom audit for {name}; found {len(matches)} named audit headers", file=sys.stderr)
    print(log, file=sys.stderr, end="" if log.endswith("\n") else "\n")
    raise SystemExit(1)
print(f"'{name}' depends on axioms: [{', '.join(expected)}]")
PY
}
audit_log check.log RKUniform.partA_unbounded_classical_order_pointwise_energy
audit_log check.log RKUniform.partA_triangular_no_order_above
