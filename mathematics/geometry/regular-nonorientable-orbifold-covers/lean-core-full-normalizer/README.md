# The core and full normalizer

This Lean supplement verifies the group-theoretic step in Part II, Section 4 of [the manuscript](../proof.md). Given a surjection from the normal surface subgroup `B` to `A_n` with the good-kernel property in `J = N_I(B)`, it proves that the actual normal core of that kernel in `G` has normalizer exactly `G` in `I` and still contains an orientation-reversing element.

The proof constructs the product of the conjugate epimorphisms over genuine quotient cosets, proves its surjectivity and identifies its kernel with the core. It derives `N_J(L) = G` from the simple-quotient structure. The final step uses the actual action of `N_I(L)` on cosets of `B`; the order comparison with `A_n` is proved in Lean.

The group-theoretic conclusion takes as inputs the good epimorphism from Section 3, classical simplicity of `A_n` for `n ≥ 8`, the original subgroup inclusions and an orientation character nontrivial on `B`, and the finite coset degree bound supplied by Potočnik, Facts 2.2–2.3. In the manuscript this bound is `84(h−2)`. The supplement does not construct the hyperbolic covering or identify its isometry group geometrically.

Build using Lean 4.24.0 and the prepared compiled dependency checkouts pinned in `DEPENDENCIES.txt`:

```sh
./verify.sh /path/to/.lake/packages
```

The runner compiles the module and checks the statements and axiom dependencies in `VerifyOrbifoldCore.lean`.
