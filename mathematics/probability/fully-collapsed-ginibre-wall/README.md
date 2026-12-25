[Research](../../../README.md) / [Probability and stochastic analysis](../README.md) · [All papers](../../../catalog/index.md)

# Free energy and microscopic limits at a collapsed Ginibre wall

Felix Dongting Fei · 17 December 2026

[**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib)

For the complex Ginibre ensemble conditioned to the right of a fixed vertical wall at $a\ge\sqrt2$, the largest tangential coordinate has the GUE Tracy–Widom limit. The corresponding rescaled distance from the wall has an independent exponential limit. These conclusions include the critical wall.

[Armstrong–Serfaty–Zeitouni](https://courant.nyu.edu/~serfaty/obstacle12.pdf) established equilibrium collapse, and [Byun](https://arxiv.org/abs/2612.26139v1) recorded the leading rate. The exact Hermite Gram representation yields the $N\log N$ and $N$ terms of the log probability, a two-coordinate bulk kernel and the marked tangential Airy law.

[Lean: exact finite wall probability (Eq. 4)](lean-exact-wall-probability/) for every positive integer size and real wall position. This does not cover the asymptotic results.

[Lean proof of Eq. (1)](lean-wall-free-energy/) gives the fixed-wall log-probability expansion through the order-N term with remainder o(N), for every fixed a ≥ √2. It does not cover the microscopic kernel or marked Airy limit.

<!-- proof packages -->

## Lean

<details>
<summary>12 proof packages</summary>

- [Finite weighted-shift trace at the Ginibre wall](lean/README.md)
- [Weak convergence of the Ginibre bulk wall process on compact windows](lean-bulk-dpp-weak/README.md)
- [Microscopic Ginibre wall: bulk kernel and compact Laplace functionals](lean-bulk-laplace-functional/README.md)
- [The critical marked Airy edge at the fully collapsed Ginibre wall](lean-critical-marked-airy/README.md)
- [The right-strip marked Airy limit at the critical Ginibre wall](lean-critical-whole-strip/README.md)
- [Exact finite Ginibre wall probability](lean-exact-wall-probability/README.md)
- [Joint law of the largest tangential coordinate and its normal mark](lean-joint-max-mark/README.md)
- [The largest tangential coordinate at the fully collapsed Ginibre wall](lean-largest-coordinate-tracy-widom/README.md)
- [Supercritical Ginibre wall: compact marked Airy limit](lean-supercritical-marked-airy/README.md)
- [Supercritical Ginibre wall: the whole upper edge strip](lean-supercritical-whole-strip/README.md)
- [Ginibre wall free energy: equation (1)](lean-wall-free-energy/README.md)
- [Weak convergence on a whole Ginibre edge strip](lean-weak-strip-law/README.md)

</details>

<!-- /proof packages -->
