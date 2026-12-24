# Alternative construction for previously established molecular Coulomb nonconvexity

Felix Dongting Fei · December 17, 2026 (original manuscript); prior-art correction December 24, 2026

[Original paper (historical version; see correction below)](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib) · [Integer certificate](verify_sites.py)

**Prior-art correction (2026-12-24).** Earlier public work by [P. Paliwal, fixed proof revision 6e73e1e7](https://github.com/betterclever/integer-charge-convexity/tree/6e73e1e76dc929ee550ebf3cdafb677b10bb0fe8) gives a ten-proton nonconvex example with all three tested electron counts strictly bound, and extensions to arbitrary additional proton sites. [D. Goel, Hexagon 2612.01736v1](https://hexagonmath.org/2612.01736v1) publicly cited that revision on December 13, 2026, and developed related positive-ion constructions. Paliwal’s separated-proton theorem with six added shadow and two distant sites also implies existence at the eighteen-proton and 26–28-electron counts. Our different technique pins three-electron negative hydrogen dimers to program effective repulsive site prices. It is an alternative construction, not a new solution of the integer-charge convexity question. The original PDF is preserved and a corrected manuscript is being prepared; its former priority framing should not be relied on. [Original public version, available by December 18, 00:39:57 UTC](https://github.com/felixfei-research/Research/blob/735eca52d3fca7bf2aca922e17e0525fa29aa1f5/chemistry/all-proton-molecular-coulomb-nonconvexity/proof.pdf).

For eighteen fixed coplanar protons, the exact nonrelativistic fermionic Coulomb ground energies satisfy \(2E(27)>E(26)+E(28)\) for one geometry. The 26-, 27- and 28-electron sectors all lie below their ionization thresholds. This concerns electronic energies at clamped nuclei.

Run the certificate with `python3 verify_sites.py`. It checks the strict discrete six-site margin, not the continuum spectral estimates.
