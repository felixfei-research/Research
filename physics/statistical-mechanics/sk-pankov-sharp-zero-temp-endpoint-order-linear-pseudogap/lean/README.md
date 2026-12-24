# Sherrington–Kirkpatrick endpoint orders and terminal cavity law

Lean verification of the actual analytic and terminal-law steps of the [paper](../sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap.pdf).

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

* Nine further modules derive the actual inverse-density limit rather than assume it. They prove uniform convergence of the integrated drift derivative and inverse path weights on bounded spatial sets separated from zero, derive the common integrable weight envelope from the fixed-time density ratio and actual displacement, and glue the limiting expectations to one locally uniform density. The declaration `SKPankov.actual_cavity_law_terminal_endpoint` then proves the actual almost-sure terminal value, exact terminal density, linear pseudogap, absence of an atom at zero, and quadratic small-field mass from the same preterminal diffusion and inverse density formula.

The analytic estimates and contact identities for the actual Parisi minimizer, the preterminal wedge in this new endpoint, finite-time density change of variables, measurable Brownian paths and their exponential supremum moment remain explicit external inputs. The local uniform inverse-density limit and almost-sure terminal convergence are now consequences, not assumed. Statements about derivatives are only applied preterminally; no derivative of the terminal sign datum, limiting slope, or full Parisi PDE construction is claimed.

## Replay

Use the pinned Lean 4.24.0 toolchain and Mathlib lockfile. From this directory:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env sh -c 'export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER.txt; lean AuditSKPankovEndpointCuts.lean && lean AuditSKPankovTerminalR2.lean'
```

The 40 named audit declarations in the added supplements use only
`propext`, `Classical.choice`, and `Quot.sound`.
[Original endpoint audit](native-audit-endpoint-cuts.json) and [inverse-density and terminal-law audit](native-audit-terminal-r2.json).
