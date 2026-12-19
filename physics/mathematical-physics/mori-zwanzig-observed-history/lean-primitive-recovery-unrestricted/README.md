# Primitive recovery and uniform hidden-orbit convergence

This Lean supplement proves the consequence immediately after Theorem 4 of [§4.3 of the manuscript](https://github.com/felixfei-research/Research/blob/f0657509db04b00d0374c2af9c4bdb34666e8c79/physics/mathematical-physics/mori-zwanzig-observed-history/proof.md#43-resolvents-and-the-exact-single-datum-test). It starts with the original Bochner-Dyson solution in Eq. (2), including the actual closure of the observed component of the original generator. It uses the same initialized hidden contraction semigroup and finite-horizon readout as the graph-feedback construction, on an arbitrary closed hidden subspace and its orthogonal complement.

Writing `J_t` for time integration, the actual graph identity and the §4.1 readout estimate give `‖J_t Sρ g − J_t w‖ ≤ ‖J_t h‖₂ / √(2ρ)` for every time in the closed finite interval and every positive friction. Contractivity and time averages then yield uniform norm convergence of the actual hidden orbit to the original Dyson solution on the full closed interval, including the final strip. This does not assume a separate hidden generator or Trotter–Kato. It does not cover the distinct §4.4 extrapolation limit or force-regularity criterion.

## Prepared replay

Use the exact [public unrestricted single-datum and prior graph-feedback packages](https://github.com/felixfei-research/Research/tree/1025c6a438419720bdb50a05f0e07e6b9251e9c9/physics/mathematical-physics/mori-zwanzig-observed-history), retaining their independently prepared compiled outputs. Use Lean 4.24.0 at 797c613e… and the same nine pinned compiled package cache.

Set `MZREC_PUBLIC_ROOT` to the exact public source tree, `MZREC_PROVIDER_OLEANS` to the colon-separated prepared prior-output directories including the unrestricted single-datum output, and `MZREC_PACKAGES_DIR` to the prepared cache. Set `MZREC_LEAN` if Lean is not on PATH. Run `bash verify.sh`. The verifier checks the prior source identities and cache pins, compiles the four new modules with named exact audits in disposable scratch, and neither downloads nor rebuilds the prepared providers.
