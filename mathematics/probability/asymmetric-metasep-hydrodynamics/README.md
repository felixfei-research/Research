[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Finite-density hydrodynamics of asymmetric maximal-entropy exclusion

**Felix Dongting Fei** · Manuscript dated December 20, 2026

This package contains the TeX source, compiled PDF, and finite cyclotomic check for the manuscript. The result concerns maximal-entropy exclusion on a finite ring in the regime `N/L → α ∈ (0,1)`, with fixed directional coefficients and admissible possibly random initial profiles. The symmetric density law is prior (Offret, Theorem 4.1). The limiting departure measures are not assumed to have densities at time zero (packed blocks give atoms); at positive time the densities are bounded. The package does not claim a hydrodynamic limit for ordinary ASEP or an infinite line.

[**Paper**](metasep.pdf) · [LaTeX](metasep.tex) · [BibTeX](citation.bib)

## Build the manuscript

A standard TeX Live installation with the AMS classes, AMS fonts and math packages, and hyperref is sufficient. No BibTeX step, shell escape, external figure, or network access is needed.

```sh
export SOURCE_DATE_EPOCH=1797724800 FORCE_SOURCE_DATE=1
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode metasep.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode metasep.tex
```

The supplied hashes identify the packaged bytes. A different TeX distribution may produce a different PDF byte stream.

## Replay the exact finite check

```sh
sha256sum -c SHA256SUMS
node cyclotomic-check.js
```

The JavaScript has no dependencies and uses exact BigInt arithmetic modulo the cyclotomic polynomial. The output totals are:

```json
{"cells":2024,"tests":22368,"wrap":1020}
```

These count configurations, exact identities, and allowed seam moves, respectively. The check does not replace the analytic proof or extrapolate to larger rings.

<!-- proof packages -->

## Lean

[The actual finite-ring directional determinant](lean/README.md)

<!-- /proof packages -->
