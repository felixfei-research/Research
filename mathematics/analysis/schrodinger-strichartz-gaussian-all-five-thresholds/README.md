# Complete local threshold classification for Gaussian Schrödinger Strichartz data

Felix Dongting Fei · 21 December 2026

At the five degenerate Schrödinger mixed-norm exponents identified by Gonçalves, Negro and Oliveira e Silva, Gaussians are strict local maximizers modulo their orbit in dimensions 1–4, with a quartic deficit but no quadratic stability. In dimension 5 they are not local maximizers at the admissible endpoint; on a nonempty interval just below it they are stable locally but not globally optimal. No global sharp constant or optimizer is identified.

- [Manuscript PDF](./schrodinger-strichartz-gaussian-all-five-thresholds.pdf)
- [Complete LaTeX source](./schrodinger-strichartz-gaussian-all-five-thresholds.tex)
- [Citation (BibTeX)](./CITATION.bib)
- [Exact arithmetic](./RATIONAL-REPLAY.js) and [expected output](./RATIONAL-REPLAY.json)

To reproduce the algebraic table with a JavaScript engine supporting BigInt, run:

~~~sh
node RATIONAL-REPLAY.js | cmp - RATIONAL-REPLAY.json
~~~

The script uses no packages, network, inputs or file writes. It checks the finite coefficient calculations, not the analytic reduction or priority. The manuscript date identifies this version.
