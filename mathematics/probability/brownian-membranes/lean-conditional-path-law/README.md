# Conditional diffuseness for Brownian membrane solutions

This supplement formalizes the conditional-law and no-strong-solution conclusions in §7 of [the flat membrane](https://github.com/felixfei-research/Research/blob/e94018831e1ea9dba09326ebe096dc72fc325256/mathematics/probability/brownian-membranes/flat-membrane.md) (blob `12447f3f09ffb40dfe4b059d098b917f3e37735f`) and §7 of [the circular membrane](https://github.com/felixfei-research/Research/blob/e94018831e1ea9dba09326ebe096dc72fc325256/mathematics/probability/brownian-membranes/circle-membrane.md) (blob `a5f4347ec647d441313c02e09083fcfe2588eda1`).

The external inputs are the joint weak uniqueness and existence of the finite common-driver couplings with continuous trajectories and pairwise separation on every positive initial interval, established earlier in the two proofs. The flat model uses the full pair of driving paths; the circular model uses the full Cartesian driving path. Paths can be extended constantly to negative times. The formalization takes the actual joint Cartesian driver–solution laws, not preassigned conditional distributions or conditional couplings. It does not construct the weak solutions, the couplings, the local-time dynamics, or either membrane geometry.

For each horizon (t>0), the formal regular conditional distribution of the ([0,t]) segment given the full driver has no atoms. The segment is represented faithfully by evaluation at rationals clipped to ([0,t]); density and continuity show that the code determines the entire segment. Conditional marginal equality follows from uniqueness of disintegration. A (k)-fold coupling bounds each singleton mass by (1/k) on one full-measure driver event, uniformly over all singleton choices; taking all (k) gives diffuseness. The proof also handles all positive rational horizons simultaneously, excludes an almost-everywhere measurable Cartesian driver functional, and proves that no positive-horizon segment can be measurable even for the completed sigma-field of the full driver in the supplied weak solution model.

## Prepared replay

Use official Lean 4.24.0 and the pinned prepared Mathlib packages and build artifacts in `lake-manifest.json`.

```sh
bash verify.sh /path/to/prepared-lake-project/.lake/packages
```

The runner verifies the toolchain, package revisions and source hashes, and builds and audits the endpoints in scratch. No earlier public Lean code is required.
