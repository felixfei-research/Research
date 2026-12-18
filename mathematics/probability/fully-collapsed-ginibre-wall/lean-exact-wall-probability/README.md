# Exact finite Ginibre wall probability

This Lean project formalizes Eq. (4) of *Free Energy and Marked Microscopic Limits at a Fully Collapsed Ginibre Wall*. For every positive integer N and real wall position a, it proves the equality between the finite Vandermonde–Gaussian density ratio on the right half-plane and the stated prefactor times the determinant of the Hermite Gram integral. The Gram uses the inner products of the evolved normalized modes in Gaussian-weighted polynomial coordinates. In those coordinates the weighted lowering shift is differentiation divided by N, so its exponential is implemented by the exact finite nilpotent series.

This project does not formalize the asymptotic free energy, local kernels, or microscopic limits.

Using the pinned Lean 4.24.0 toolchain and Mathlib revision in the manifest, run:

```sh
lake build
lake env lean Verify.lean
```

The commands above are the standard Lake route with a complete prepared cache. The independently exercised route was the direct replay below; the standard Lake route was not run in that replay.

## Direct replay with a prepared official cache

Run from this package directory with the pinned Lean toolchain, the nine clean dependency checkouts named by the lock, and prepared official Mathlib artifacts in the Mathlib checkout. Git, Python 3, and a shell with `cp -as` are required. The replay makes no downloads and writes only to a disposable directory.

```sh
set -eu
test "$(lean --short-version)" = 4.24.0
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
test "$(git hash-object lake-manifest.json)" = edcf97e1242693de4239c09b6fc34d0558863970
project="$PWD"
dep_path="$(python3 - <<'PY'
import json, pathlib, subprocess
root = pathlib.Path(".lake/packages").resolve()
packages = json.load(open("lake-manifest.json"))["packages"]
assert len(packages) == 9
paths = []
for p in packages:
    d = root / p["name"]
    assert subprocess.check_output(["git", "-C", str(d), "rev-parse", "HEAD"], text=True).strip() == p["rev"]
    assert not subprocess.check_output(["git", "-C", str(d), "status", "--porcelain", "--untracked-files=no"], text=True).strip()
    paths.append(str(d / ".lake/build/lib/lean"))
print(":".join(paths))
PY
)"
mathlib="$project/.lake/packages/mathlib"
test "$(git -C "$mathlib" rev-parse HEAD)" = f897ebcf72cd16f89ab4577d0c826cd14afaafc7
scratch="$(mktemp -d)"
overlay="$scratch/overlay"
out="$scratch/out"
mkdir "$overlay" "$out"
cp -as "$mathlib/.lake/build/lib/lean/Mathlib" "$overlay/"
cd "$mathlib"
for rel in \
  Mathlib/MeasureTheory/Integral/Gamma \
  Mathlib/Algebra/Polynomial/HasseDeriv \
  Mathlib/Algebra/Polynomial/Taylor
do
  if [ -L "$overlay/$rel.olean" ] && [ ! -e "$overlay/$rel.olean" ]; then
    printf 'Dangling cache link: %s\n' "$overlay/$rel.olean" >&2
    exit 1
  fi
  if [ ! -f "$overlay/$rel.olean" ]; then
    mkdir -p "$(dirname "$overlay/$rel.olean")"
    LEAN_PATH="$overlay:$dep_path" lean -j1 -s65536 -o "$overlay/$rel.olean" "$rel.lean"
  fi
done
cd "$project"
export LEAN_PATH="$out:$overlay:$dep_path"
lean -j1 -s65536 -o "$out/GinibreWall.olean" GinibreWall.lean
lean -j1 -s65536 Verify.lean
test "$(git hash-object lake-manifest.json)" = edcf97e1242693de4239c09b6fc34d0558863970
```

The `Verify.lean` command checks the named theorem statement and prints its kernel axiom dependencies.
