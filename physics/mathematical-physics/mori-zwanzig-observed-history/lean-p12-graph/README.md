# Weighted Sobolev Stability of Causal Mori–Zwanzig Histories

Lean verifies the zero-initial causal graph-history stability estimate (P.12) in §7.3 of [the source manuscript](https://github.com/felixfei-research/Research/blob/9e1984ef/physics/mathematical-physics/mori-zwanzig-observed-history/proof.md), with the graph equation (H.1) and the filtered Laplace symbol (H.9).

Given two genuine strongly continuous contraction semigroups isometrically compressed to the same finite observation space, the theorem constructs the original and surrogate projected responses and continuous orthogonal states. Both satisfy (H.1) in the original infinitesimal generator graph. For causal weighted Sobolev input of order (0<s\le 2), it proves (P.12) with the displayed constant and the actual weighted positive-half-line (L^2) norm. The Fourier–Plancherel operator, analytic filtered symbol, contour causality, and smooth-to-(L^2) continuation in the original closed graphs are derived in Lean. The generator is the right derivative of the semigroup at zero. This does not assert the full arbitrary-initial-state results of §4.1 or the general raw-memory and pole claims of §7.4.

The endpoint is `MZResidue.P12_actual_graph_history_sobolev_stability`. The exact toolchain is Lean 4.24.0, compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The author compiled the frozen sources cumulatively on the pinned native toolchain; the exact final audit passed with ten standard-only axiom reports. The clean thin replay below reconstructs the unchanged author input in a disposable directory. It is a recipe, not a claim of an independently executed full rebuild.

Use Bash and prepare trusted build artifacts and clean checkouts at the nine revisions in `lake-manifest.json`. Set `LEAN_BIN` and `MATHLIB_PACKAGES` to absolute paths. From this directory run:

```sh
set -eu
: "${LEAN_BIN:?Set the absolute path to Lean 4.24.0}"
: "${MATHLIB_PACKAGES:?Set the absolute path to the prepared package directory}"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir "$scratch/src" "$scratch/out"
cp -- ./*.lean lake-manifest.json lakefile.toml lean-toolchain modules.txt replay.sh source-git-blobs.txt "$scratch/src/"
while read -r hash name; do
  case "$name" in
    *.lean)
      if test ! -f "$scratch/src/$name"; then
        test "$(git hash-object "../lean-local-positive-residue/$name")" = "$hash"
        cp -- "../lean-local-positive-residue/$name" "$scratch/src/$name"
      fi ;;
  esac
  test "$(git hash-object "$scratch/src/$name")" = "$hash"
done < source-git-blobs.txt
python3 - "$MATHLIB_PACKAGES" <<'PY'
import json, pathlib, subprocess, sys
root = pathlib.Path(sys.argv[1])
for p in json.load(open("lake-manifest.json"))["packages"]:
    d = root / p["name"]
    def git(*args):
        return subprocess.check_output(["git", "-C", str(d), *args], text=True).strip()
    if git("rev-parse", "HEAD") != p["rev"] or git("status", "--porcelain"):
        raise SystemExit(f"Dependency does not match its clean lock: {d}")
PY
cd "$scratch/src"
TMPDIR="$scratch/out" bash replay.sh
```

Only the 15 exact byte-identical Lean modules are taken from the public sibling, which preserves their existing single location. No public sources or dependency artifacts are modified by this recipe.
