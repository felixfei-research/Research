# Source and verification note: all-topology manuscript

The 29 December 2026 paper and its LaTeX source are the matching checked edition.

| File | Bytes | SHA-256 |
|---|---:|---|
| [full-topology-proof.tex](full-topology-proof.tex) | 30,562 | `352ef476a2595975eb74039c4112b57605b496936aedb5b8fea972311ac84b0b` |
| [full-topology-proof.pdf](full-topology-proof.pdf) | 305,043 | `e8ba4952acad96525e8c5bb914c82d2d073b566f75289d2bf7669d1dd8bc74cd` |

The source builds with ordinary pdfLaTeX and the AMS, mathtools and hyperref packages:

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode full-topology-proof.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode full-topology-proof.tex
```

The supplied eleven-page PDF was compiled successfully in two passes, with resolved references and all pages inspected. Rebuilding may change the PDF timestamp or ID. The mathematical argument received two independent internal model-based checks, and the final text and PDF were checked against the reviewed proof. These checks are not external human peer review. The five existing Lean packages correspond to the 17 December simply connected manuscript, not to the new proof for multiply connected domains.

The full claim is the scalar and Dirac Faber–Krahn comparison as formulated by [Duran–Mas–Sanz-Perela](https://arxiv.org/abs/2507.18698v2), Conjectures 1.3 and 1.1, with their stated nonnegative-mass and interior-angle conditions. The earlier [publicly traceable simply connected PDF](https://github.com/felixfei-research/Research/blob/d9404640abf51dfe25d400eb816473e7ca9d348f/physics/mathematical-physics/simply-connected-quantum-dot-faber-krahn/proof.pdf) was added on 17 December 2026, 15:33:47 UTC. The new proof is a distinct extension.

AI systems were used for mathematical exploration, proof development, manuscript drafting, and independent internal proof checks. The selection and direction of the research were set by the author. These internal checks are not external peer review.
