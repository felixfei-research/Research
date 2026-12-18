# Periodic Stokes Palm variance: the three- and four-dimensional lower bounds

The finite-volume theorems `CaflischStokes.actual_stokes_palm_linear_d3` and `CaflischStokes.actual_stokes_palm_log_d4` prove the directional Palm lower bounds in [Part II, equation (1)](https://github.com/felixfei-research/Research/blob/204acd4e60956ae58cb13ce235a58b9d1d57d3f3/physics/mathematical-physics/caflisch-luke-variance-growth/proof.md) from the local Stokes and sampling inputs of the proof. They give the orders `L` in dimension three and `log L` in dimension four for each sufficiently large admissible volume, both under Palm sampling and under uniform-particle sampling in a nonempty environment. The constants and cutoff inequalities are explicit.

The proof includes the common-space reciprocal influence, the expected full response expansion, conditional Bernoulli projections, the lower-bound amplification of the flattened Stokes trials, exact sine orthogonality on shifted cubic grids, and a constructed family of disjoint four-dimensional conic lattice shells with cardinality of order the fourth power of the radius. It proves the transfer from the rescaled to the physical velocity, the mean estimate from the expected Stokes energy and packing, and the size-biased sampling domination.

The weak Stokes spaces and loads, common-space representers and local correctors, their uniform energy and local-readout inputs, and the original conditional Bernoulli and marked Palm laws are supplied through explicit hypotheses. The package does not construct the hard-core process, Stokes PDE solutions, or the solenoidal correctors, and does not derive those probabilistic identities from raw Poisson input. It does not formalize Part I or the matching upper bound.

Use Lean 4.24.0, the checked dependency lock and the unchanged [Frobenius probe module](https://github.com/felixfei-research/Research/blob/204acd4e60956ae58cb13ce235a58b9d1d57d3f3/physics/mathematical-physics/caflisch-luke-variance-growth/lean/CaflischLuke.lean) from the preceding `lean/` directory.

```sh
bash verify.sh /path/to/pinned/.lake/packages ../lean/CaflischLuke.lean
```
