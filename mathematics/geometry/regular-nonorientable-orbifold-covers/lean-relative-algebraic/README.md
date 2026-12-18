# The relative full-normalizer theorem: the algebraic family

This verifies the group-theoretic statement of Part II of [the nonorientable orbifold-cover manuscript](../proof.md). It constructs the characteristic common kernel of the mod-five characters on the original genus-(m+1) surface presentation. The mod-five quotient is the product of m copies of Z/5, hence the enlargement has exact odd index 5^m, and the fifth power of an orientation reverser supplies a reverser in the enlarged subgroup.

For the resulting fixed subgroup B, the existing surjection lower bound and bad-map proportion yield a good epimorphism for every sufficiently large n. The original core construction then gives a subgroup L with full ambient normalizer G, an orientation reverser, finite index, and B/L isomorphic to the product of [G:B] copies of the actual alternating group A_n. The levels are distinct and inherit torsion-freeness from the starting subgroup. The theorem `OrbifoldRelative.actual_relative_after_modfive_enlargement` is the combined declaration.

The geometric inputs are the original and enlarged surface presentations, the genus formula yielding genus 2+5^m(m−1), and the NEC signature, area and finite coset-index bounds used in Parts II §§1, 3–4. Classical simplicity of A_n and the stated description of its automorphism group are inputs. The supplement does not construct hyperbolic quotient surfaces, coverings, or the isometry-lifting identification.

With Lean 4.24.0 and the prepared dependency checkouts at the commits in `DEPENDENCIES.txt`, run:

```sh
./verify.sh /path/to/.lake/packages
```

The runner checks the exact earlier sources in the sibling `lean-alternating-epimorphisms`, `lean-bad-epimorphism-proportion` and `lean-core-full-normalizer` directories. For detached replay, supply their source directories with `ORBIFOLD_LOWER_DIR`, `ORBIFOLD_BAD_DIR` and `ORBIFOLD_CORE_DIR`. It compiles into disposable scratch and audits the theorem statements and dependencies.
