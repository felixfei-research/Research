# Full integrated reconstruction for finite-dimensional observations

This Lean supplement verifies the full ambient reconstruction (H.5) in §4.2 for a finite-dimensional observation space and arbitrary ambient complex Hilbert space. The initial datum belongs to the observed subspace and to the original generator domain, witnessed by the actual right-semigroup-derivative graph pair ((a,La)). The hidden trajectory and its readout come from the auxiliary contraction semigroup and the original feedback graph. The signed Duhamel term is the genuine Bochner semigroup convolution, not an assumed solution identity. This reconstruction uses the ambient evolution and does not assert computational savings or a raw orthogonal generator.

## Replay

Use the exact Lean 4.24.0 and Mathlib cache from the [H.4 supplement](https://github.com/felixfei-research/Research/tree/3580502ff3554cd7077c998b06125a24e83efb70/physics/mathematical-physics/mori-zwanzig-observed-history/lean-observed-h4) and the two P.12 and §4.1 replay outputs on which it depends. Separately prepare the exact [Dyson necessity supplement](https://github.com/felixfei-research/Research/tree/2153db320cbc10c94ef8a0e38bfe3a584e00c857/physics/mathematical-physics/mori-zwanzig-observed-history/lean-dyson-necessity) using its own instructions; only its triangular Bochner Fubini and joint-continuity results are reused here. The runner verifies the selected original source identities.

The Dyson necessity verifier normally removes its output. To keep both required OLeans, copy the two exact public source directories to a new work directory and change only the cleanup line in the copied verifier. This is a prepared-dependency replay recipe; the public source directories and compiler cache remain untouched. From the H.5 source directory, with absolute `LEAN_BIN` and `MATHLIB_PACKAGES` already set:

```bash
set -euo pipefail
export LEAN_BIN MATHLIB_PACKAGES
: "${LEAN_BIN:?set the official Lean binary}"
: "${MATHLIB_PACKAGES:?set the prepared package directory}"
DYSON_SOURCE="$(cd ../lean-dyson-necessity && pwd -P)"
export DYSON_SOURCE
dyson_work="$(mktemp -d)"
mkdir "$dyson_work/out"
cp -R -- "$DYSON_SOURCE" "$DYSON_SOURCE/../lean-raw-range-necessity" "$dyson_work/"
copy="$dyson_work/lean-dyson-necessity/verify-dyson-necessity.sh"
python3 - "$copy" <<'PY'
import pathlib, sys
p = pathlib.Path(sys.argv[1])
original = p.read_text()
line = """trap 'rm -rf -- "$out"' EXIT"""
if original.count(line) != 1:
    raise SystemExit("Unexpected verifier cleanup line")
p.write_text(original.replace(line, ":", 1))
PY
TMPDIR="$dyson_work/out" bash "$copy" "$MATHLIB_PACKAGES"
set -- "$dyson_work"/out/mz-dyson-necessity.*
test "$#" -eq 1
test -f "$1/MZRawRangeNecessity.olean"
test -f "$1/MZRawDysonNecessity.olean"
export DYSON_OLEANS="$1"
```

Keep `dyson_work` until the H.5 replay finishes, then remove it. The copied verifier retains its exact compiler, dependency and source-hash checks, compile commands and theorem audit.

Set `LEAN_BIN`, `MATHLIB_PACKAGES`, `P12_BASE_OLEANS`, `P12_UNIVERSAL_OLEANS`, and `FEEDBACK_OLEANS` as in the H.4 replay. Also set `H4_SOURCE` and `H4_OLEANS` to that exact supplement's source and verified build output directories, and `DYSON_SOURCE` and `DYSON_OLEANS` to the corresponding exact Dyson necessity directories. Then run:

```bash
./replay-observed-h5.sh
```

All new modules build in an isolated temporary output directory. The verifier prints both the theorem statements and their axiom dependencies.
