# The fifth-order obstruction to the uniform Runge–Kutta stability certificate

This Lean supplement checks [Part II, §4 of the paper](https://github.com/felixfei-research/Research/blob/da83d38b/mathematics/numerical-analysis/explicit-runge-kutta-energy-stability/proof.md), referencing the existing `RKUniform.lean` implementation without changing it.

`RKUniform.no_classical_order_five_uniform_certificate` rules out the positive-semidefinite certificate (3.4), at every positive parameter, for any finite real explicit tableau with fifth-order one-step accuracy on all smooth exact real-plane ODEs and nonnegative weights. The proof derives all three identities in (4.1) using the actual recursive stages and explicit exact solutions. Stages of weight zero are retained and no row-sum condition on the prescribed times is imposed.

`RKUniform.no_order_five_psd_certificate_with_sentinel` also covers the fifth-order zero-initial-sample tests in the version with a virtual zero-time, zero-weight sentinel. The masked certificate is checked on active coordinates only, with the equal-time comparisons to the sentinel still included. A zero row gives the exact zero sample by `RKUniform.sentinel_stage_sample_zero`.

This is the certificate obstruction, not the realization or necessity theorem, stage merging, a smooth fixed-field counterexample, or the general order ceiling.

From the directory containing the exact baseline files and this module, run `bash verify-order-five-certificate.sh` with the pinned Lean compiler and previously prepared locked dependency caches in `.lake/packages`. The verifier compiles the two modules in disposable scratch and checks the named theorem axioms.
