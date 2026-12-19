# Brownian span gap exponents on the same Brownian path

This supplement assembles the principal conclusions of Part II of [the manuscript](https://github.com/felixfei-research/Research/blob/21c140bb7785656b1252affa685c35d8079e2d15/mathematics/probability/brownian-span-gaps/proof.md#part-ii-local-boundary-dimension-and-the-rank-exponent-of-brownian-span-gaps). The main declaration is `BrownianSpanGlobal.partII_actual_all_windows_and_ranks`. It uses the identical bridge-plus-independent-normal endpoint path and the same relative span set in both prior arguments.

On one probability-one event, every real open interval meeting the relative span frontier has Hausdorff dimension and lower/upper dyadic box dimension one half for the intersected frontier. For the box convention the theorem gives the actual log-limit of the minimum number of closed dyadic grid cells, not an estimated proxy. Both signed counts of actual components with relative closure inside the interval have the asserted small-cutoff logarithmic limit, including all non-dyadic cutoffs. The frontier is nonempty, compact, perfect, and has empty interior. For both phases the j-th length, defined by the strict-threshold count quantile, lies between the two powers with exponents -2±δ for all sufficiently large j. In the positive phase the proof identifies this quantile exactly with the one from nondegenerate components of the closed span set; closure is a length-preserving bijection at every positive threshold.

The earlier upper and window-localization supplements take independent bridge, modulus, reflection/sign-block, fixed rational microscopic level/energy/oscillation, reverse endpoint, and Gaussian ramp inputs. These remain explicit. The initial span interval is derived from the sign-block law, and the missing unit lag from a pinned bridge and the continuous normal endpoint. This does not construct Brownian motion, independently derive the fixed rational-window microscopic input, or address Part I or Part III.

## Prepared replay

The provider table pins 39 exact sibling source files. Set `SPAN_SOURCES` to a colon-separated list of the three exact sibling source folders (the upper, local lower, and all-window localization supplements), and `SPAN_OLEANS` to the matching prepared provider output directories. Set `MATHLIB_PACKAGES` to the locked built package directory and `LEAN_BIN` to official Lean 4.24.0. The script checks the source and package revisions, rebuilds the exact ramp-law and its direct consumer in disposable scratch, then checks the new endpoint and prints the axiom audits. It does not cold-build the provider closure or mutate any inputs.

```sh
./verify.sh
```
