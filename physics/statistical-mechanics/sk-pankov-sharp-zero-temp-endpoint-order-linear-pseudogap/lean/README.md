# Sherrington–Kirkpatrick endpoint orders and terminal cavity law

Lean verification of specific analytic steps of the [paper](../sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap.pdf).

* Given the actual contact identities and the stated heat-barrier,
  density-ratio, and derivative estimates, the first eight additional
  modules establish the two-sided orders for the Parisi coefficient and
  center density, the moment estimates, and the sharp order for its
  derivative using the stated coercivity input. The main declarations are
  `SKPankovContact.gamma_and_center_orders_from_original_contact_inputs`
  and `SKPankovContact.gamma_prime_sharp_endpoint_after_actual_gamma_and_center`.
* The next eight modules prove the actual terminal measure density from
  its preterminal densities, linear pseudogap, evenness, continuity,
  absence of an atom at zero, and positive quadratic small-field mass,
  given the preterminal wedge and locally uniform inverse-density limit
  away from zero. They also prove almost-sure terminal convergence of the
  bounded-magnetization additive-noise equation with integrable
  coefficient, backward contraction of monotone inverse trajectories,
  exact terminal-time comparison and uniform convergence on earlier
  strips for all terminal spatial values.
  See `SKPankov.actual_terminal_cavity_pseudogap` and
  `SKPankov.actual_inverse_trajectory_terminal_uniform_limit`.
* The previous inverse-flow wedge estimate is unchanged
  (`SKPankov.linear_wedge_from_inverse_flow`).

The construction and analytic estimates for the actual Parisi minimizer,
the Brownian-bridge and heat-Duhamel inputs, exact inverse density
change-of-variables, and convergence of the full weighted inverse-density
expectation remain external where stated. This is not an unconditional
formalization of the full Parisi PDE or the full manuscript.

## Replay

Use the pinned Lean 4.24.0 toolchain and Mathlib lockfile. From this directory:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env sh -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER.txt; lean AuditSKPankovEndpointCuts.lean'
```

The 26 named audit declarations in the added supplement use only
`propext`, `Classical.choice`, and `Quot.sound`.
[Exact audited scope and source hashes](native-audit-endpoint-cuts.json).
