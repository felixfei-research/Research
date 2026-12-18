# The negative bipartite dimension classification

For complex local dimensions `m,n` with `(m-1)(n-1) > 2`, no finite
conjunction of weak real polynomial inequalities in the matrix entries
characterizes separability, even when the input is promised to be a density
matrix. Lean indexes the dimensions as `m=r+1` and `n=s+1`.
Separability is the convex hull of normalized product projectors, and a density
matrix is positive semidefinite with trace one.

This formalizes the bipartite dimension reduction in [Part I, §5 of the
manuscript](../proof.md). The proof uses the exact 2×4 and 3×3
obstructions in [the companion](../lean-bipartite-obstruction/) and embeds each
smaller local space by a coordinate isometry. Zero padding preserves
trace and positivity, and preserves and reflects separability: a positive
product summand cannot have a nonzero coordinate outside the embedded support.
The proof also derives the exact substitution of every real matrix-coordinate
polynomial under this padding, and handles the interchange of the two factors.

This is the negative direction only. It does not formalize the small-dimension
PPT characterization, the positive classification, the multipartite case,
or an obstruction to Boolean combinations of polynomial conditions.

With the locked prepared dependencies, run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /path/to/.lake/packages ../lean-bipartite-obstruction
```

The checker verifies the exact companion source bytes, then builds the
companion imports and this supplement serially into disposable scratch.

The exact companion source provider is public commit
`fd3d197dd1547083012f8665062a933e572f7068`; its 34 Lean source
blobs are recorded in `base-source-blobs.txt`. The companion audit is
included in the exact source comparison but need not be rebuilt for this supplement.
