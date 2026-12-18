# Spectral oscillation of the printed matched-rectangle room spray

This is a Lean verification of the disconnected room-spray count asymptotics in “Spray and placement” of the [Jordan drum paper](https://github.com/felixfei-research/Research/blob/fa2558c1b1943c5365b87dbb6ebf9e21503ca907/mathematics/analysis/minkowski-measurable-jordan-drum-no-second-weyl-coefficient/proof.md). It uses the printed block-constant scales, epoch endpoints and energy sampling, not a different spray realization. For the allowed generator choice, type A is the height-one pair of widths 1 and 3/2 and type B is twice width 5/4. The two types have the same total area.

The theorem `EndoSpray.printed_room_spray_spectral_oscillation` proves two strictly ordered finite subsequential limits of the normalized Weyl remainder of the explicitly summed spectrum for every 1 < D < 2. The block exponent is 2q, the cumulative number of pairs is J_n = sum_{k=1}^n k^(2q), and the scale is J_n^(-1/D) for J_{n−1} < j ≤ J_n. The epochs use N_k = 2^(2^k) and sample the energy (J_{N_k} J_{N_{k+1}})^(1/D). The proof works for every natural q for this disconnected spectral assertion, hence for the range used in the paper before the later placement estimates. It verifies the exact step-integral identity of Eq. (2), the actual parities of room types at the selected energies, dominated convergence away from the countable mode thresholds, and strict separation of the two profile integrals. Strict separation uses real Gaussian Poisson summation and convexity of individual direct or dual heat terms, followed by the exact count-to-heat Laplace identity and absolute Mellin integration.

The formalized spectrum is the classical separated Dirichlet rectangle spectrum, with ordered positive-index mode pairs counting multiplicities. The continuous rectangle operator and its separation-of-variables theorem, connected-domain gluing, Jordan boundary/tube asymptotics, and transfer of the spectral limits to the connected Jordan domain are not formalized. This is not the full Jordan-domain theorem. The previously published finite rectangle certificate is unchanged and is not needed by this supplement.

`VerifyPrintedEndo.lean` checks the exact types and axioms of the printed scale, energy sampling, step formula, strict profile comparison, and disconnected-spray oscillation endpoints.

Use official Lean 4.24.0 (compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and an already prepared official cache for `lake-manifest.json` (Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`). With that compiler on PATH and an absolute path in `LEAN_PACKAGES`, run from the supplement directory:

```bash
set -euo pipefail
test "$(lean --githash)" = 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
shasum -a 256 -c SHA256SUMS
python3 - "$LEAN_PACKAGES" <<'PY'
import json, pathlib, subprocess, sys
root = pathlib.Path(sys.argv[1]).resolve(strict=True)
for p in json.load(open("lake-manifest.json", encoding="utf-8"))["packages"]:
    dep = root / p["name"]
    git = lambda *cmd: subprocess.check_output(["git", "-C", str(dep), *cmd], text=True).strip()
    if git("rev-parse", "HEAD") != p["rev"] or git("status", "--porcelain", "--untracked-files=no"):
        raise SystemExit(f"Unexpected checkout: {p['name']}")
    if p["name"] == "mathlib" and not (dep / ".lake/build/lib/lean").is_dir():
        raise SystemExit(f"Missing compiled dependency: {p['name']}")
PY
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for d in "$LEAN_PACKAGES"/*; do
  [ -d "$d/.lake/build/lib/lean" ] && LEAN_PATH="$LEAN_PATH:$d/.lake/build/lib/lean"
done
while IFS= read -r src; do
  lean -j1 -s65536 -o "$out/${src%.lean}.olean" "$src"
done < replay-order.txt
shasum -a 256 -c SHA256SUMS
```
