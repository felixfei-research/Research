# Actual harmonic-conformal annular obstruction for quantum layers

This source-only package verifies the decisive final analytic obstruction in the [paper](../proof.pdf), §4. The earlier [period-obstruction package](../lean/README.md) remains independent and unchanged.

The first module derives the normalized holomorphic power lift from maximum modulus and proves the circle-period contradiction for an actual derivative on the annulus. The second obtains the Cauchy–Riemann equation from the real C¹ planar metric, selects a uniform orientation by connectedness, and conjugates if needed. The third proves the obstruction directly for an actual C² harmonic-conformal three-coordinate map: symmetric Hessians and trace-zero harmonicity give the holomorphic complex gradient. The metric gives complex isotropy and squared norm 2 of the normalized vector. Monodromy forces the exponent to be −1, and the real coordinate periods make every coefficient real, contradicting isotropy. No planarity, orientation, assumed power representation or primitive-period identity is imposed.

The surface conformal compactification and end exponent, logarithmic-potential metric convergence and scale escape, exterior dual norm/Poisson estimates and strong convergence to the C² harmonic map with exact metric, and spectral implication remain external. This is the final analytic obstruction, not the entire geometric proof or conjecture.

## Replay

All three sources are new; the previous independent LuRowlett.lean is preserved but not imported or counted in this replay.

Use Python 3, Git, the checked-in Lean 4.24.0 toolchain and fixed Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The runner checks the exact [source order](source-order.txt), [relative shared sources](shared-sources.tsv), dependency revisions and source fingerprints, and 137 named toolchain modules. It builds fresh project objects in a temporary isolated workspace. The runner rebuilds 17 explicit stock gaps from pinned source, and any other missing objects. Use --source-only-stock for a fully source-built replay, --packages PATH for an existing read-only pinned checkout, or --cache-overlay PATH for a trusted object tree. Default per-process memory limit: 6144 MB; sequential replay.

[SHA256SUMS](SHA256SUMS) pins package inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 9 distinct explicit audits, using only propext, Classical.choice and Quot.sound. [verification.json](verification.json) records scope, toolchain and exact native replay counts.
