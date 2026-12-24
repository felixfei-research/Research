[Research](../../../README.md) / [Partial differential equations](../README.md) · [All papers](../../../catalog/index.md)

# Nonexistence for the Born–Infeld equation with two point charges and a bounded background

Felix Dongting Fei · Manuscript dated December 20, 2026

The manuscript gives a bounded-diffuse-background counterexample to Byeon–Ikoma–Malchiodi–Mari Question 3 in every spatial dimension at least three. It also shows that extending Maniscalco–Mari Theorem 1.6 to spacetime dimension 3+1 fails already in flat spacetime. It identifies the exact vector displacement and scalar tilt limits for this one family under whole-space mollification. It does not address pure point sources, a general concentration law, or the validity of the theorem in its original dimension.

[**Paper**](manuscript.pdf) · [LaTeX](manuscript.tex) · [BibTeX](citation.bib)

## Files

- `manuscript.pdf`: typeset paper.
- `manuscript.tex`: complete AMS-LaTeX source; references are included in the file.
- `born-infeld-atomic-caps-symbolic-v1.py`: supplementary symbolic algebra check (Python 3 and SymPy). It checks the scalar oscillator and cap identities, the three-dimensional endpoint flux, and the convexity-defect identity. It does not replace the analytic proof or simulate sources.
- `SHA256SUMS`: checksums for the PDF, TeX source, fixture, and this README.

## Replay

In a directory containing the extracted files:

```sh
sha256sum -c SHA256SUMS
python3 -B born-infeld-atomic-caps-symbolic-v1.py
```

The script was replayed with Python 3.12.16 and SymPy 1.14.0. Use the ordinary Python interpreter (not `-O`), since the checks are implemented with assertions.

For a fresh PDF, put the TeX source alone in a clean directory and run the following twice-pass build with an existing TeX Live installation providing AMS-LaTeX, Latin Modern, geometry, and hyperref:

```sh
export SOURCE_DATE_EPOCH=1797724800
export FORCE_SOURCE_DATE=1 TZ=UTC LC_ALL=C
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error manuscript.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error manuscript.tex
```

The supplied PDF was built with pdfTeX 1.40.26 (TeX Live 2025/dev/Debian). Byte-for-byte PDF reproduction requires the same TeX packages and fonts; builds with other versions may differ in bytes.

<!-- proof packages -->

## Lean

[The axial cancellation, saturated dipole threshold and defect estimates](lean/README.md)

<!-- /proof packages -->
