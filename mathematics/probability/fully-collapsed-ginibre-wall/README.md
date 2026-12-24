# Free energy and microscopic limits at a collapsed Ginibre wall

Felix Dongting Fei · 17 December 2026

[Paper](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib)

For the fixed half-plane wall $a\ge\sqrt2$ in the complex Ginibre ensemble, this paper finds the $N\log N$ and $N$ log-probability corrections, the microscopic two-coordinate bulk kernel, and the marked tangential Airy law, including the critical wall. The standard unmarked Hermite/Airy asymptotics are inputs; the conditional marked law and full-strip tightness are the advances. Earlier work of [Armstrong–Serfaty–Zeitouni](https://courant.nyu.edu/~serfaty/obstacle12.pdf) and [Byun](https://arxiv.org/abs/2612.26139v1) established the equilibrium and leading-rate context. No moving-wall, mixed-phase, or joint two-edge result is claimed.

[Lean: exact finite wall probability (Eq. 4)](lean-exact-wall-probability/) for every positive integer size and real wall position. This does not cover the asymptotic results.

[Lean proof of Eq. (1)](lean-wall-free-energy/) gives the fixed-wall log-probability expansion through the order-N term with remainder o(N), for every fixed a ≥ √2. It does not cover the microscopic kernel or marked Airy limit.
