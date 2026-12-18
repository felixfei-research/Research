# Lean check: lattice port incidence and jump-rate weights

This supplement checks the finite lattice incidence and per-port rate calculation in [Unscaled cell limits and exact clock constants for high-level Sierpiński gaskets](https://github.com/felixfei-research/Research/tree/6b0a668/mathematics/probability/chk-unscaled-gasket-cell-limit-clock).

**Coverage statement.** The Lean file verifies that the cells incident to a vertex \(v\) are exactly those whose lattice anchor has \(v\) as a port. Consequently the incidence count is one plus the number of positive coordinates of \(v\). For distinct incident cells, the defined local rate is \(2/m_v\), where \(m_v\) is that incidence count; the rate is symmetric under exchange of the cells. This formalizes the finite lattice calculation, not the stochastic convergence to the cell process, stationarity of a process, or any of the asymptotic clock constants.

The unchanged source `GasketRates.lean` passed a narrow-import Lean 4.24.0 check against Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Its three printed axiom audits report only `propext`, `Classical.choice`, and `Quot.sound`.

- Source Git blob: `bf041a413032af7122224aac8defd6e2e236156e`
- Source SHA-256: `587524459b126aaadd1af786267b0de5364cf2de56d9ed76496493c62cd85bb3`

## Replay

```sh
lake exe cache get  # optional, to fetch the pinned Mathlib cache
lake build
lake env lean GasketRates.lean
```

The audited statements are `CHK.mem_incident_iff`, `CHK.actual_incidence`, and `CHK.boundary_incidence_rate`. The symmetry statement is `CHK.portRate_symmetric` in the same source.
