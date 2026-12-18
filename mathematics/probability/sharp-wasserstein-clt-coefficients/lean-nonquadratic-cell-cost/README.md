# The nonquadratic rank-one cell-cost counterexample

This Lean project formalizes the independent shifted-cell counterexample in Part I, §5 of *Sharp Wasserstein Central Limit Coefficients at Every Lattice Rank*. It treats every real exponent `p > 1`, except `p = 2`, and every positive span and perpendicular shift. The law is the pushforward of normalized Lebesgue measure on the half-open fundamental interval; using a half-open rather than closed interval does not change the uniform law. Its phase is normalized additive-circle Haar measure, its coordinate means are `0` and `b`, and its finite power cost is strictly smaller than that of the independent shifted-cell law. The strict comparison is proved by differentiation under the integral and positive variance.

This project does not formalize the central limit theorem or compute the optimal nonquadratic cell cost.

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
test "$(git hash-object lake-manifest.json)" = deff5887db0da52e097d92840abe132d2d39eede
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
  Mathlib/MeasureTheory/Group/FundamentalDomain \
  Mathlib/MeasureTheory/Measure/Haar/Quotient \
  Mathlib/Order/Filter/AtTopBot/Floor \
  Mathlib/Topology/Algebra/Order/Floor \
  Mathlib/MeasureTheory/Integral/IntervalIntegral/Periodic
do
  if [ ! -f "$overlay/$rel.olean" ]; then
    mkdir -p "$(dirname "$overlay/$rel.olean")"
    LEAN_PATH="$overlay:$dep_path" lean -j1 -s65536 -o "$overlay/$rel.olean" "$rel.lean"
  fi
done
cd "$project"
export LEAN_PATH="$out:$overlay:$dep_path"
lean -j1 -s65536 -o "$out/CellCost.olean" CellCost.lean
lean -j1 -s65536 Verify.lean
test "$(git hash-object lake-manifest.json)" = deff5887db0da52e097d92840abe132d2d39eede
```

The final command checks the named theorem statement and prints its kernel axiom dependencies.
