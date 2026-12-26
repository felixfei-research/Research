# Exact finite signed spectrum and one-mark reduction for Rubinstein–Duke

This package verifies the finite signed spectral reduction in §2, equation (2), of the [paper](../rubinstein-duke-zero-field-renewal-gap.pdf). It reuses exactly the earlier [microscopic intertwining source](../lean/README.md) with the original vacancy swaps, individual sign births at rate d, and marked death retaining the killing diagonal.

The new modules construct the conditional Walsh inverse and orthogonality on actual occupied-sign fibers, reconstruct the full sign space, and prove the two-way eigenvalue correspondence with occupied-mark sectors. Summed singleton functions give the one-mark generator comparison. The positive resolvent follows from finite-dimensional linear algebra and positive/negative-part estimates. Actual swap and end-toggle involutions give weighted selfadjointness under weight (2d)^|S|, proportional to the occupancy product weight. Square-root similarity to a real symmetric matrix yields spectral-to-quadratic comparison; no assumed positive Perron eigenvector or irreducibility is needed for that comparison.

The final theorem proves that the minimum of the actual smallest positive occupancy eigenvalue and positive least one-mark eigenvalue occurs in the full signed spectrum and excludes every smaller positive signed eigenvalue, given those sector minima and order properties. Their existence/attainment and positivity, fast occupancy mixing, current martingale and weak limit, sharp survival exponent and cubic asymptotic remain external. This verifies the finite spectral reduction, not the entire cubic-limit paper.

## Replay

The eight-module replay has seven new sources plus one exactly pinned relative reference to the previous lean/SignedKilledSector.lean. Its one prior audit is included in the 24 replay audits and is not counted as new.

Use Python 3, Git, the checked-in Lean 4.24.0 toolchain and fixed Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From this directory:

```sh
lake exe cache get
python3 replay.py
```

The runner checks the exact [source order](source-order.txt), [relative shared sources](shared-sources.tsv), dependency revisions and source fingerprints, and 136 named toolchain modules. It builds fresh project objects in a temporary isolated workspace. No stock-source gaps were needed in the checked native run; the runner builds any missing objects from pinned source. Use --source-only-stock for a fully source-built replay, --packages PATH for an existing read-only pinned checkout, or --cache-overlay PATH for a trusted object tree. Default per-process memory limit: 6144 MB; sequential replay.

[SHA256SUMS](SHA256SUMS) pins package inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 24 distinct explicit audits, using only propext, Classical.choice and Quot.sound. [verification.json](verification.json) records scope, toolchain and exact native replay counts.
