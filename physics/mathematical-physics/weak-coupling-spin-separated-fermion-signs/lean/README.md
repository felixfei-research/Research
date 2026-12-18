# Lean certificate: almost-everywhere rigidity of the separated signs

Companion to “Optimizing separated signs” in Felix Dongting Fei’s weak-coupling spin-separated fermion-signs manuscript.

Suppose the product of the two shifted ratios is nonnegative almost everywhere under the actual triple product of a probability measure with itself and Lebesgue measure. An unequal pair would give a nonempty negative-product interval of positive Lebesgue measure. Applying the almost-everywhere product theorem twice and choosing an almost-everywhere anchor proves that the ratio is essentially constant. This certificate does not construct the traces or establish the tangent-space or energy theorem.

With Elan, run from this directory:

```sh
lake exe cache get
lake build FermionSign
lake env lean Verify.lean
```
