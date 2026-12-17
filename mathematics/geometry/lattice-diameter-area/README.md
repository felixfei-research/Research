# The Bárány–Füredi Lattice-Diameter Area Conjecture

Felix Dongting Fei · December 17, 2026

For every integer n ≥ 6, the maximum area of a convex lattice polygon with at most n lattice points on any line is n²−5. Bárány and Füredi gave the attaining construction. This computer-assisted proof establishes the sharp upper bound without classifying optimizers.

[Proof](proof.md) · [PDF](proof.pdf) · [LaTeX](proof.tex) · [Cite](citation.bib)

Build the native AMS LaTeX source with `pdflatex proof.tex` twice (standard TeX Live with Latin Modern and microtype).

## Reproduce the finite checks

Run `node 20261215-barany-furedi-lattice-area-max-v1.js` for n = 6 through 22 and `python3 20261215-barany-furedi-lattice-area-max-v1.py` for the large-parameter certificates. Use Python 3.10 or newer without `-O`, which disables assertions. Neither script requires external libraries or data.

[JavaScript](20261215-barany-furedi-lattice-area-max-v1.js) · [Python](20261215-barany-furedi-lattice-area-max-v1.py)
