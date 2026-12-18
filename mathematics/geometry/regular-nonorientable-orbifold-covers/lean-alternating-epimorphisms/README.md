# Alternating quotients of a nonorientable surface presentation

This Lean supplement verifies the five-square and epimorphism-count assertions in Part II, §2, “Abundant surjections,” of [Regular nonorientable covers of compact hyperbolic 2-orbifolds](https://github.com/felixfei-research/Research/blob/3c076b673e90fa7a7e0c14f2820b152668e96a76/mathematics/geometry/regular-nonorientable-orbifold-covers/proof.md), by Felix Dongting Fei.

For every n ≥ 8, the target is the actual alternating subgroup of permutations on n letters. The proof verifies five-square completion within that subgroup and proves generation by the explicit odd- and even-case generator pairs. For the group with k+7 generators and its one ordered product-of-squares relator, the number of surjective homomorphisms to the alternating subgroup is at least (n!/2)^k. The proof uses the actual presented-group universal property, and different choices of the k free generator images give different homomorphisms. The source uses an equivalent block indexing of the k+7 generators to mark the two generating slots, k free slots, and five completing slots.

This supplement does not prove the hyperbolic surface presentation theorem, the bound on bad quotient maps, the full-normalizer assertion, or the resulting covering theorem.

With Lean 4.24.0 and prepared Mathlib dependencies at the revisions in `DEPENDENCIES.txt`:

```bash
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages
```
