# The three multipartite obstructions

Whenever at least three local factors of a finite complex system have dimension
at least two, none of the three weak-polynomial-conjunction presentations
in [Part I, §1 of the manuscript](../proof.md) exists. The result covers the
whole Hermitian trace-one hyperplane, the density-matrix promise, and the
unnormalized separable cone. For the cone it excludes even a finite conjunction
without any homogeneity or invariance requirement.

The proof first identifies the already formalized additive separable cone
with the nonnegative scalar multiples of the actual convex hull of unit local
product projectors. The proof handles zero local vectors and arbitrary
finite nonempty local dimensions. On trace one the normalizing scalar is
exactly one. The three conclusions then follow by literal restriction from
the earlier formalized multipartite density obstruction. The cardinal form
constructs the three independent qubit embeddings from the dimensions.

No new strict-PPT or open-set obstruction is used or claimed. This supplement
concerns three or more nontrivial local factors, not the other factor-count
cases or arbitrary Boolean combinations of tests.

With the locked dependencies, run:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /path/to/.lake/packages ..
```

The second argument is the manuscript directory. Published source providers
and exact hashes are listed in `upstream-commits.txt` and
`upstream-sources.txt` and are not copied into this supplement.
