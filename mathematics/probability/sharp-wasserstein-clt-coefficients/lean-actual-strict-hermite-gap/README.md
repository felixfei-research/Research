# A strict Hermite gap for the actual two-dimensional Wasserstein CLT

Lean formalization of the qualitative all-exponent result in [Part III, §§1–3 of the manuscript](https://github.com/felixfei-research/Research/blob/0c788572ae240e056e58d90aefb1755f322ae539/mathematics/probability/sharp-wasserstein-clt-coefficients/proof.md#part-iii-a-strict-gap-in-the-hermite-coefficient-for-the-multivariate-wasserstein-clt). For each real exponent (2<p<infty), the ordered liminf/limsup of the scaled transport distance is strictly between zero and (a\|(x^2-1,y^2-1)\|_{L^p(\gamma_2;\ell^2)}), where (a=1/(6\sqrt2)). The laws are the actual IID sums divided by (\sqrt n) of independent copies of ((Y,Y')), with (Y=(G+E-1)/\sqrt2), (G\sim N(0,1)), (E\sim\operatorname{Exp}(1)), and all indicated independences. The cost is the Euclidean norm raised to the (p)th power, with the (p)th root taken after integrating; the Lean distance is its coupling infimum.

The displayed Lean theorem takes one explicit external input, exactly the **scalar higher-moment bound** used in §2: for some finite (q>p), the actual scalar normalized quantile velocities stay bounded in (L^q(\gamma_1)). The paper obtains this input from the upper bound in Bonis, *Improved rates of convergence for the multivariate Central Limit Theorem in Wasserstein distance*, Corollary 1, Eq. (5) in arXiv:2305.14248v4, applied in dimension one at exponent (q), together with the classical optimality of monotone rearrangement for the scalar convex power cost. Those two external results are not reproved. The input is not quantile convergence, an assumption about the two-dimensional optimum, or the strict inequality itself.

The development proves the first-order scalar displacement by Fourier inversion of the actual smoothed law, proves its (L^p) convergence from the stated higher moment, and identifies the product quantile image with the independent vector sum. It constructs a compact Gaussian-measure-preserving shear commutator in CDF coordinates. Both integrations by parts and the resulting strict integrated cost variation are included. The transport upper bound is from the realized graph coupling and its (L^p(\gamma_2;\ell^2)) displacement limit. A bounded 1-Lipschitz sine test of one coordinate gives the positive lower limit for every (p) in the stated range. No assertion is made about the sharper numerical (p=4) inequalities of §4, universal best multipliers, other laws, other exponents, or Parts I–II.

Named endpoints: `HermiteGap.actual_iid_Wasserstein_strict_gap`, `HermiteGap.allP_scaled_actual_gap`, `HermiteGap.explicit_paired_iid_law`, and `HermiteGap.actual_quantile_Lp`.

## Prepared replay

Use Lean 4.24.0 and the prebuilt exact nine dependency checkouts listed in `lake-manifest.json`:

```sh
HERMITE_PACKAGES_DIR=/path/to/prepared/.lake/packages bash verify-strict-hermite-gap.sh
```

Set `HERMITE_LEAN` to the matching Lean executable if needed. The wrapper checks the compiler hash, package revisions, tracked checkout cleanliness, and payload checksums. It compiles the listed sources in isolation and checks the named standard-axiom reports. It does not bootstrap dependencies, write to their shared cache, or require a Lake build. Cli is source-checked but not imported.
