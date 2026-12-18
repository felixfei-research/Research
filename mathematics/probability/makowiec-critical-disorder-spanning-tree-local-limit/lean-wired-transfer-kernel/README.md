# Wired transfer-current regularization

This supplement formalizes the real Hilbert-space assertion in the manuscript's “Unbounded networks and regularization” section. It uses positive conductance and summable incident conductance at each vertex. Edges are individually labelled and oriented, so parallel and boundary-crossing edges retain their coordinates. The graph and convergence statements apply on real ℓ²; the vanishing vertex kernel additionally requires connectedness and infinitely many vertices.

The physical weighted gradient has a closed graph and a finitely supported form core. For positive shift the vertex solution is constructed in that graph and satisfies the shifted weak form equation. The regularized edge operator is a positive contraction, increases in quadratic order as the shift decreases, and converges strongly to the orthogonal projection onto the closure of the gradient range. The finite wired operators are the projections onto gradients of potentials supported on each finite vertex set, and they converge strongly to the same limit. The entrywise limits agree, with the positive-shift entry explicitly paired against the signed weighted incidence vectors, head minus tail. The construction of a random forest, the PWIT, and the sampled local convergence theorem are not included.

Replay with Lean 4.24.0 and the pinned Mathlib dependencies listed in `lake-manifest.json`. Given their compiled Lake package directory:

```sh
bash verify.sh /path/to/.lake/packages
```

The audit prints the theorem types and their axiom dependencies.
