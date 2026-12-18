# The thin-corner Laplace asymptotic

This verifies Eq. (5) in Part III, Section 2 of [the random-displacement manuscript](../proof.md). On an actual probability space, for a corner event and nonnegative measurable energy on that event, the theorem proves the logarithmic limit of the unnormalized corner Laplace integral. If the corner-tail cost has coefficient κ ≥ 0 on a scale A regularly varying at zero of index −α < 0, the limit is (1+α) α^(−θ) κ^(1/(1+α)) λ^θ, where θ = α/(1+α) and λ > 0. The zero-cost case allows an atom at zero.

The proof constructs the restricted energy law, verifies its normalization and pushforward identities, and proves the limit by upper and lower exponential integral estimates on a finite mesh. It does not assume a Laplace principle. This is the single-site input to Part III, not an integrated-density-of-states or Poisson edge result.

Build with Lean 4.24.0 and prepared dependency checkouts at the commits in `DEPENDENCIES.txt`:

```sh
./verify.sh /path/to/.lake/packages
```

The runner builds in disposable scratch and audits both theorem statements and axiom dependencies.
