[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Planar nonmagnetic vortex Morse index: reproduction

Felix Dongting Fei · Manuscript dated December 20, 2026

The manuscript proves `ind_R(u_n) <= n(n-1)` for every positive integer winding number of the standard vortex on the whole plane. It uses the real Hessian and counts strictly negative directions. The package does not assert exact indices for the certified finite band, any kernel theorem, or any result for a magnetic vortex or a vortex on a bounded sample.

[**Paper**](manuscript.pdf) · [LaTeX](manuscript.tex) · [BibTeX](citation.bib)

<details>
<summary>Reproduce the finite calculations</summary>

## Contents

- `manuscript.pdf` and `manuscript.tex`: the English AMS manuscript.
- `del-pino-vortex-effective-tail-rational-check-v1.py`: the global lower-profile sign polynomial and the effective uniform count for all integers `n >= 180`, including the rational exterior estimate.
- `del-pino-vortex-shifted-profile-rational-check-v1.py`: the exact polynomial sign checks needed to improve the lower profiles at `n = 9, 10`.
- `del-pino-vortex-finite-inertia-outward-verifier-v1.py`: the lower-form and certified inertia check for all 171 degrees `9 <= n <= 179`.
- `SHA256SUMS`: checksums of the six files above.

There are no data files, downloaded tables, external executables or network calls in the three calculation sources. The literature steps at degrees 1–8 are mapped in Section 5 and are not part of this replay. In particular the degree-4 lower barrier is Rens' Lemma 4, Eq. (13), and the cited degree-4 and degree-5–8 upper certificates were not rerun in the December 24 independent check. The December 24 Mac arm64 replay directly ran the original outward interval verifier for 9–179 under Python 3.10.4 and NumPy 2.2.6 with all 34 bands passing and exit code 0; the universal/shifted profile coefficient signs were independently rederived with standard-library exact fractions, and the original rational tail calculation was replayed. This later check did not rerun the original SymPy routines.

## Run the checks

The tested software was CPython 3.12.16, NumPy 2.3.5, and SymPy 1.14.0. NumPy is used only by the finite interval verifier; the rational checkers use SymPy, and the uniform-tail sums use standard-library exact fractions and integer square roots.

From the unpacked directory, with those dependencies already available:

```sh
sha256sum -c SHA256SUMS
export PYTHONOPTIMIZE=0 PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python -B del-pino-vortex-effective-tail-rational-check-v1.py
python -B del-pino-vortex-shifted-profile-rational-check-v1.py
python -B del-pino-vortex-finite-inertia-outward-verifier-v1.py 9 179
```

Do not use `python -O` or `python -OO`: the checkers use assertions. With default NumPy arithmetic settings, the final computation can take a few minutes. The acceptance markers, in order, are `UNIVERSAL_PROFILE_POLYNOMIAL PASS`, `ALL_DEGREE_TAIL PASS FROM 180`, `SHIFTED_PROFILE_CERTIFIED 9`, `SHIFTED_PROFILE_CERTIFIED 10`, and `FINITE_INERTIA_PASS` after the final finite band `(177, 179)`. An assertion failure, unresolved residual, or missing marker is not a certificate. Printed times and diagnostic decimal margins are not acceptance thresholds.

The finite check assumes correctly rounded IEEE-754 binary64 arithmetic with round-to-nearest and gradual subnormal handling (no flush-to-zero, excess-precision temporaries, or compiler fast-math transformations of the NumPy arithmetic). It uses `numpy.nextafter` for an outward endpoint after each elementary operation. The numerical block LDL transpose proposal is not evidence by itself: the enclosure tests certify the signs of its exact dyadic blocks and strict positive row diagonal dominance of the residual against the mathematically derived lower trace matrix. For a stricter local replay that aborts on overflows, invalid operations, and division by zero without changing the source:

```sh
python -B - <<'PY'
import runpy, sys
import numpy as np
assert np.finfo(np.float64).nmant == 52
assert np.nextafter(np.float64(0), np.float64(1)) > 0
assert np.float64(np.finfo(np.float64).tiny) * np.float64(0.5) > 0
np.seterr(over="raise", invalid="raise", divide="raise", under="ignore")
sys.argv = ["del-pino-vortex-finite-inertia-outward-verifier-v1.py", "9", "179"]
runpy.run_path(sys.argv[0], run_name="__main__")
PY
```

## Typeset the manuscript

A standard pdfLaTeX setup with AMS classes, amssymb, mathtools and hyperref is sufficient. Run twice in a writable copy:

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode manuscript.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode manuscript.tex
```

The supplied PDF is the corrected manuscript; small metadata or font differences across TeX installations do not affect the mathematics or the certificate.

</details>

<!-- proof packages -->

## Lean

[Uniform profile and variational bracketing inequalities](lean/README.md)

<!-- /proof packages -->
