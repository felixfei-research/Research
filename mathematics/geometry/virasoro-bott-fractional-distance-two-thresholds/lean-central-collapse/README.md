# Short horizontal loops in the Virasoro–Bott center

This Lean project formalizes the central-collapse construction in *Two thresholds for fractional Sobolev distance on the Virasoro–Bott circle group*. For every real center displacement and every exponent 0 ≤ s < 3/2, explicit piecewise-smooth loops in lift coordinates achieve that displacement with arbitrarily small inhomogeneous Fourier Sobolev length. The construction uses positive-derivative circle lifts with smooth inverse, verifies the Eulerian velocities and the horizontal central derivatives in the paper's coordinates, and proves exact holonomy and length-preserving reversal.

The formalization uses the coordinate formula for the central right velocity as the definition of horizontality. It does not formalize the abstract Virasoro–Bott group or the base-distance and critical-separation theorems.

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
test "$(git hash-object lake-manifest.json)" = 7bf7679d532654bbacfe85db5ef0c4142e417361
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
  Mathlib/Analysis/SumOverResidueClass \
  Mathlib/Analysis/PSeries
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
lean -j1 -s65536 -o "$out/VirasoroCollapse.olean" VirasoroCollapse.lean
lean -j1 -s65536 Verify.lean
test "$(git hash-object lake-manifest.json)" = 7bf7679d532654bbacfe85db5ef0c4142e417361
python3 - <<'PY'
import json, subprocess
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = ".lake/packages/" + p["name"]
    assert subprocess.check_output(["git", "-C", d, "rev-parse", "HEAD"], text=True).strip() == p["rev"]
    assert not subprocess.check_output(["git", "-C", d, "status", "--porcelain", "--untracked-files=no"], text=True).strip()
PY
```

The `Verify.lean` command checks the named theorem statement and prints its kernel axiom dependencies.
