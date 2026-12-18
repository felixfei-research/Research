# Lean certificate: finite Haar-parent support criterion

This verifies the finite-outcome support criterion in [the paper](../isotropic-steering.md), §2 and §7, in its direct ray-integral formulation. For any fixed probability law on the compact space of unit rank-one projectors (in particular the Haar parent), the actual complex matrix moments of a finite Markov response attain a Hermitian tuple if and only if every Hermitian support inequality holds. The Lean endpoint `IsotropicBorel.isotropic_rank_one_parent_support_iff` includes the paper's target `pᵢ[(1−η)I/d+ηPᵢ]`.

The proof constructs the compact convex range of joint probability measures of fixed parent marginal, realizes its support maximum by a measurable finite argmax including ties, and applies finite-dimensional separation and disintegration. The output response is a Markov kernel, and the moment equalities hold for every complex matrix entry. The paired real form is the trace pairing for Hermitian tests. This does not formalize the conversion to a complex Gaussian radial expectation, the visibility threshold, or optimality.

## Prepared-cache replay

Use Lean 4.24.0 (compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and a trusted prepared dependency cache matching `DEPENDENCIES.txt`. The verifier reuses the six exact files of the neighboring [standard-Borel supplement](../lean-standard-borel-outcomes/) as pinned in `upstream-git-blobs.txt`. An isolated checkout can set `ISOTROPIC_BOREL_ROOT` to the byte-identical prerequisite directory.

```sh
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages
```

The script neither downloads nor modifies dependencies.
