# Finite Polynomial Tests for Separability: Part I Classification

This Lean companion verifies the numbered classification theorem in [Part I, Section 1](../proof.md#1-the-classification). For arbitrary finite complex tensor products with nonempty local bases, the following three presentations are each equivalent to the same dimension criterion:

1. A finite weak polynomial conjunction characterizing separability on the Hermitian trace-one slice.
2. Such a conjunction exact on the promise of a physical density matrix.
3. A finite weak conjunction of homogeneous local-unitary invariant polynomials for the unnormalized separable cone.

After deleting one-dimensional factors, the criterion allows zero or one retained factors, or two of sizes m and n with (m−1)(n−1) ≤ 2. The proof transports the actual product-state convex hull, positive cone, and unitary actions through the index identifications. It uses the already formalized multipartite density obstruction for three or more retained factors and the bipartite classification for two. In the zero- and one-factor cases it constructs the tests using positive semidefiniteness.

The exact external premises are the sufficiency direction of the Horodecki–Horodecki–Horodecki [Theorem 3](https://arxiv.org/pdf/quant-ph/9605038#page=8) in dimensions 2×2 and 2×3, with second-factor partial transpose (Eq. (16)). The main declaration is `CDBipartite.partI_classification`, audited by `VerifyCDPartI.lean`. This companion does not verify the other parts, open-set, strict-PPT, or fixed-cut refinements, or arbitrary Boolean descriptions.

With Lean 4.24.0 and the pinned prepared package cache, run:

```sh
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages ..
```

The immutable public dependency providers and source hashes are recorded in `upstream-commits.txt` and `upstream-sources.txt`. Their Lean files are not copied here.
