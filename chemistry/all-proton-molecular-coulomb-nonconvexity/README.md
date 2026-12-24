[Research](../../README.md) / [Chemistry](../README.md) · [All papers](../../catalog/index.md)

# A negative-hydrogen-dimer construction for molecular Coulomb energy nonconvexity

Felix Dongting Fei · December 17, 2026 (original manuscript); prior-art correction December 24, 2026

[Revised paper](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib) · [Integer certificate](verify_sites.py)

**Prior-art correction (2026-12-24).** Earlier public work by [P. Paliwal, fixed proof revision 6e73e1e7](https://github.com/betterclever/integer-charge-convexity/tree/6e73e1e76dc929ee550ebf3cdafb677b10bb0fe8) gives a ten-proton nonconvex example with all three tested electron counts strictly bound, and extensions to arbitrary additional proton sites. [D. Goel, Hexagon 2612.01736v1](https://hexagonmath.org/2612.01736v1) publicly cited that revision on December 13, 2026, and developed related positive-ion constructions. Paliwal’s separated-proton theorem with six added shadow and two distant sites also implies existence at the eighteen-proton and 26–28-electron counts. [G. Jiang and X. Liu, Hexagon 2612.01926v2](https://hexagonmath.org/2612.01926v2) (v1 December 14, 2026; v2 December 16) independently gave positive- and negative-ion examples using nine protons (Theorem 1.1, Proposition 3.1) and positive-ion vacancy price programming (Corollary 6.1). Our different technique pins three-electron negative hydrogen dimers to program effective repulsive site prices. It is an alternative construction, not a new solution of the integer-charge convexity question. The corrected PDF and source are the current revision; the former priority framing has been removed. [Original public version, available by December 18, 00:39:57 UTC](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/chemistry/all-proton-molecular-coulomb-nonconvexity/proof.pdf).

**Spinful dependency citation.** The neutral hydrogen dimer estimate used in the proof is supplied by [Anapolitanos–Sigal, Theorem 1.2](https://arxiv.org/abs/1205.4652v2) and [Anapolitanos–Lewin–Roth, Theorem 5 and Remark 7](https://arxiv.org/abs/1902.06683). The spinless-only remainder paper is not the source of the full physical lower bound.

For eighteen fixed coplanar protons, the exact nonrelativistic fermionic Coulomb ground energies satisfy $2E(27)>E(26)+E(28)$ for one geometry. The 26-, 27- and 28-electron sectors all lie below their ionization thresholds. This concerns electronic energies at clamped nuclei.

Run the certificate with `python3 verify_sites.py`. It checks the strict discrete six-site margin, not the continuum spectral estimates.

<!-- proof packages -->

## Lean

- [Lean check of the six-site arithmetic](lean/README.md)
- [Lean certificate for the six-site repulsive spectator construction](lean-spectator/README.md)

<!-- /proof packages -->
