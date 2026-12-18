# Critical Dirichlet eigenfunctions of the largest-Hessian operator

This supplement verifies the sufficiency direction and full equivalence of Theorem 2 in [Circumradius and Dirichlet eigenfunctions for the largest-Hessian operator](https://github.com/felixfei-research/Research/blob/fa2558c1b1943c5365b87dbb6ebf9e21503ca907/mathematics/analysis/truncated-laplacian-circumradius-dirichlet/proof.md), by Felix Dongting Fei.

For a bounded nonempty open convex domain in finite real Hilbert dimension at least two, the critical positive viscosity eigenfunction with continuous zero boundary trace exists exactly when a minimum enclosing ball's center is interior. The proof constructs strict convex exhaustion, the locally uniform limit and its viscosity equation, and an explicit supporting-cap comparison giving the zero boundary trace. It reuses the earlier circumradius and boundary-necessity proofs.

The named external input is the strict-domain Dirichlet eigenfunction existence theorem of [Birindelli–Galise–Ishii, Theorem 13](https://arxiv.org/pdf/1902.08822#page=15), restricted to the largest Hessian eigenvalue and zero drift. The supplement does not assume a limiting solution, a viscosity stability theorem, or zero trace on the limiting domain.

With official Lean 4.24.0 and prepared dependency builds at the commits in `DEPENDENCIES.txt`, run:

```bash
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages
```

The verifier takes the exact earlier sources from sibling directories. In a detached review, set `CIRCUMRADIUS_BASE` to a directory containing the byte-identical files listed in `upstream-git-blobs.txt`.
