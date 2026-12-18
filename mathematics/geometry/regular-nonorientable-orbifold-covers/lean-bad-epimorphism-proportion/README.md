# The proportion of bad alternating epimorphisms tends to zero

This Lean supplement verifies the limiting bad-epimorphism proportion stated in Part II, §3 of [Regular nonorientable covers of compact hyperbolic 2-orbifolds](https://github.com/felixfei-research/Research/blob/3c076b673e90fa7a7e0c14f2820b152668e96a76/mathematics/geometry/regular-nonorientable-orbifold-covers/proof.md), by Felix Dongting Fei. For the surface group presentation of genus at least 27 in a fixed finite-index normal inclusion, it forms the actual surjective maps to the alternating group and tests badness by whether the kernel normalizer in the overgroup is larger than the base. It proves that the fraction of those bad maps goes to zero.

The proof derives the reduction to prime-order intermediate quotient subgroups, the injection defined by conjugation through an actual quotient map, the symmetric-group prime-cycle and commuting-pair bounds, a sufficient uniform factorial gap, and the limiting ratio. The previously verified [epimorphism lower count](https://github.com/felixfei-research/Research/tree/aae08572a61f9b8a5e2a9880ce20f815f4af8276/mathematics/geometry/regular-nonorientable-orbifold-covers/lean-alternating-epimorphisms/) supplies the denominator bound.

The inputs not proved here are the classical identification of automorphisms of the alternating group with the symmetric group in these degrees, the standard nonorientable surface presentation, and the standard NEC generating and area data for the prime-index overgroups (the specified generators and relators, and the area identity of §3). This does not prove the subsequent core construction, the full isometry group or the covering theorem.

Use Lean 4.24.0 and the exact prepared Mathlib dependencies in `DEPENDENCIES.txt`:

```bash
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages
```

The runner checks the exact adjacent lower-count source and compiles it in disposable output. For a detached review, set `ORBIFOLD_LOWER_DIR` to the directory with the byte-identical lower-count source.
