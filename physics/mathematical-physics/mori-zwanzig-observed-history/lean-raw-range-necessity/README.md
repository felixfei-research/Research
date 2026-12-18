# Theorem 1: necessity of the original-domain range criterion

This Lean supplement proves the necessity direction of [(R.1) in Theorem 1](../proof.md#2-when-every-datum-works-with-the-original-domain). For a closed, dissipativity-shifted ambient complex linear partial operator L and hidden closed subspace K, all-data solvability of the original integrated equation on one interval [0,T], T > 0, implies (λ − QL)(D(L) ∩ K) = K for every real λ > ω. Here Q is the orthogonal projection onto K; D(L) is the original domain, not a closure of the projected domain. The statement uses Lean's actual `LinearPMap` graph. Closedness of the hidden subspace supplies its orthogonal projection instance.

The proof derives the local growth and restart bounds, uses the ambient closed graph and Baire category to bound the hidden operator images, passes the finite Laplace integral into the original domain, and obtains the raw range by a norm-convergent geometric inverse. It does not establish the converse, the all-data criterion on the ambient space H, or the admissibility statement (R.2).

## Replay

With Lean 4.24.0 and prepared build artifacts for the nine clean dependencies pinned in `DEPENDENCIES.txt`:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify-raw-range.sh /absolute/path/to/.lake/packages
```

The verifier checks the compiler revision, dependency revisions, and exact source bytes. It builds in a disposable directory and audits the named theorem. No dependencies are fetched and no repository files are modified.
