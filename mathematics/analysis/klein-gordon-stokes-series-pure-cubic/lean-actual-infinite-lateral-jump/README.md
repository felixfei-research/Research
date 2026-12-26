# Actual infinite lateral Borel–Laplace jump for Klein–Gordon

This source-only supplement extends [the slit residue, sector growth and Laplace contour](../lean-slit-residue-sector-laplace/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). Prior packages and manuscript are unchanged.

For c(3)=1/3, nonnegative C,q and |c(j)|≤Cq^j for odd j≥3, let U and G be the actual Borel field and full nonlinear source constructed in the previous supplements. The true slit residue is R=(2μ)⁻¹P±3Gμ, μ=√8, with the actual common source limit Gμ. The regularized pole primitive removes the log exactly, and a horizontal bank and far-right connector estimate combine with the principal negative-axis logarithmic jump to control actual truncated Laplace sums. Beyond symmetric endpoints w±=μ+x±iY, x,Y>0 sufficiently small, the infinite tails along unit directions p±=w±/|w±| satisfy an exponentially small bound after multiplication by exp(rμ).

The main theorem proves that as real r tends to positive infinity, the normalized difference exp(rμ)(V+(r)−V−(r)) of the two true infinite directional Borel-Laplace integrals tends to −2πiR in Wiener norm. The orientation is upper minus lower. No boundary values on the cut are assumed; the finite bank estimates and dominated logarithmic majorant suffice. This is an asymptotic, not an exact entire jump identity at fixed r. It is not yet identification of the named physical unstable and stable inner solutions or third sine coefficient; absolute convergence of the complete Stokes coefficient series, nonvanishing of R, and the breather conclusion are outside this supplement.

## Replay

122 modules: 10 new and 112 byte-identical shared references. 213 distinct explicit audits, 12 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned sources and 137 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Sixteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 213 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
