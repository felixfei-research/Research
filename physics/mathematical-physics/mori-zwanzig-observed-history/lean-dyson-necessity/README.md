# Theorem 1: necessity of the Dyson admissibility criterion

This Lean supplement proves the all-hidden-data necessity direction for the Bochner Dyson equation in [Theorem 1](../proof.md#2-when-every-datum-works-with-the-original-domain). For the ambient strongly continuous, exponentially bounded semigroup and its closed partial generator L, suppose PL is closable and the original Dyson equation with its actual graph closure has a continuous solution and L¹ output on one interval [0,T], T > 0, for every hidden-space datum. Then the original-domain criterion (R.1) holds, and the resulting local raw evolution satisfies the finite-time bound (R.2) with the **original** PL on every orbit starting in D(L) ∩ K.

The proof establishes the triangular Bochner identity for actual L¹ forcing and transfers it to the closed output graph. It constructs the raw evolution, proves original-domain invariance, and obtains a uniform L¹ norm bound from a closed graph and an almost-everywhere convergent subsequence. It does not prove sufficiency, the corresponding criterion for all data in the ambient space, or an orthogonal generator theorem.

## Replay

Use Lean 4.24.0 and the prepared dependency artifacts pinned in the adjacent [raw-range package](../lean-raw-range-necessity/DEPENDENCIES.txt):

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-dyson-necessity.sh /absolute/path/to/.lake/packages
```

The verifier checks the compiler and dependency revisions, then rebuilds the unchanged raw-range source and this supplement in a temporary directory. It audits the named endpoint without downloading dependencies or changing repository files.
