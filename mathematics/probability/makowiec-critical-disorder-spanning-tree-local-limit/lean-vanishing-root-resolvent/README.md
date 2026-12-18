# Zero-shift limit for the rooted vertex resolvent

This supplement proves the vanishing right-hand side in the manuscript's discussion following equation (3), for the actual real shifted form resolvent. On any connected infinite network with summable positive incident conductances, the operators `ε Rε` converge strongly to zero on the real vertex ℓ² space. The proof uses density of the vertex components of normals to the closed gradient graph: an orthogonal vertex vector would give an ℓ² element of the zero-gradient kernel. Scaling the edge component of a normal yields an explicit strong convergence estimate in the shifted graph. No spectral representation or spectral gap is assumed.

The root diagonal has modulus at most one for each positive shift. The expectation tends to zero for an almost surely connected rooted network family under a finite measure if its positive-shift rooted entries are measurably represented. No identification with finite-graph normalized traces, PWIT law or its measurable representation, or sampled forest convergence is proved here.

The exact dependency is the adjacent [wired transfer-current supplement](../lean-wired-transfer-kernel/) as published at [its frozen source](https://github.com/felixfei-research/Research/tree/f79f256bdcb2820af8f47fc4a15e95095d8dcc4d/mathematics/probability/makowiec-critical-disorder-spanning-tree-local-limit/lean-wired-transfer-kernel). The verifier checks its source hashes and uses its locked Lean 4.24.0 package revisions.

```sh
bash verify.sh /path/to/.lake/packages
```

The optional second argument is the path to the unchanged provider directory. Verification prints the five endpoint statements and axiom dependencies.
