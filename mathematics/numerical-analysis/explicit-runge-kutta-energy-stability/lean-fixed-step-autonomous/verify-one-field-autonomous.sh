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
  test "$(git hash-object "$here/RKClockAutonomous.lean")" = aa886915da879f85226a32cf90007aca68882d36
  test "$(git hash-object "$here/RKOneFieldAutonomous.lean")" = 1b7a3087732544ef54768f2f0bb0bcf46459f66e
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
cp "$here/RKClockAutonomous.lean" .
"$leanbin" -o RKClockAutonomous.olean RKClockAutonomous.lean >check.log 2>&1 || {
  cat check.log >&2
  exit 1
}
test -s RKClockAutonomous.olean
test "$(git hash-object RKClockAutonomous.lean)" = aa886915da879f85226a32cf90007aca68882d36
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
audit_log check.log RKUniform.rk_fixed_step_autonomous_iff_nonautonomous
cp "$here/RKOneFieldAutonomous.lean" .
"$leanbin" -o RKOneFieldAutonomous.olean RKOneFieldAutonomous.lean >one-field.log 2>&1 || {
  cat one-field.log >&2
  exit 1
}
test -s RKOneFieldAutonomous.olean
test "$(git hash-object RKOneFieldAutonomous.lean)" = 1b7a3087732544ef54768f2f0bb0bcf46459f66e
test "$(inputs)" = "$paths"
audit_log one-field.log RKUniform.one_small_autonomous_field_with_varying_equal_norm_starts
