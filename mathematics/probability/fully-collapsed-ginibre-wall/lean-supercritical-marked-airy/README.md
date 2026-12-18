# Supercritical Ginibre wall: compact marked Airy limit

This supplement formalizes the supercritical compact Laplace-functional conclusion in [Section 4](../proof.md) of *Free Energy and Marked Microscopic Limits at a Fully Collapsed Ginibre Wall* (Felix Dongting Fei). It uses the original finite conditioned Vandermonde–Gaussian law, the coordinates \(u=N(\Re z-a)\), \(v=N^{2/3}(\Im z-\sqrt2)\), and every fixed \(a>\sqrt2\). The theorem covers nonnegative measurable tests supported in a compact window.

The [classical unmarked GUE/Hermite edge inputs](https://arxiv.org/abs/hep-th/9211141) are explicit: the strong convergence of the scaled Hermite projections to the self-adjoint Airy projection and the locally uniform convergence of their kernels to \(\sqrt2K_{\rm Ai}(\sqrt2v,\sqrt2w)\). The proof treats those inputs as hypotheses in `EdgeHermiteInput`. Starting from them it derives the wall shift, Gram inverse, edge evaluation vectors, scaled finite kernel, compact Fredholm series and the exponential-mark factorization. The mark density is \(2ae^{-2au}\) for \(u>0\).

The principal endpoints are `GinibreWall.edge_actual_ginibre_marked_Airy_compact_Laplace` and `GinibreWall.edge_limiting_marks_factor`. This supplement does not formalize a separate weak point-process topology, the critical case \(a=\sqrt2\), whole-strip tightness, or the Tracy–Widom maximum.

## Replay

Run `./verify-edge-laplace.sh` with Lean 4.24.0 and trusted prepared artifacts for all nine revisions in the incumbent lock. The verifier checks the precise compiler and dependency pins and rebuilds the exact source closure in a disposable directory. It does not download anything or mutate the preparation. Use `GINIBRE_PAPER_ROOT` for a detached copy and `DEPENDENCY_ROOT` for prepared dependency checkouts outside the incumbent layout. If the bulk companion is outside the default sibling layout, set `GINIBRE_BULK_ROOT` to the checked-out bulk companion.
