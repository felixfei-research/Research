# Sherrington–Kirkpatrick endpoint orders and terminal cavity law

The main declaration `SKPankov.actual_SK_Pankov_endpoint_from_heat_and_uniform_fourth` verifies the paper's endpoint deductions relative to the stated physical and cited analytic inputs.

- Two-sided sharp Parisi coefficient and derivative orders; center-density scale.
- The preterminal density wedge, actual almost-sure terminal value, locally uniform density limit away from zero, exact terminal law, a continuous nonnegative even linear pseudogap, absence of an atom at zero, and two-sided quadratic small-field mass.
- The original tilted Brownian bridge density ratios and moment contact identities are derived from the stated bridge and Itô/full-support inputs. The original Gaussian third-derivative bound is derived from the heat-sign barrier and uniform fourth derivative by an exact finite-difference argument. The preterminal wedge and terminal locally uniform inverse-density limit are consequences rather than supplied hypotheses.

**Scope.** The actual Parisi PDE/minimizer construction and regularity, tanh and erf comparisons, uniform A and fourth-derivative heat-Duhamel bounds, cited bridge/log-concavity and full-support/Itô moment laws, coercivity, finite-time flow construction and inverse-density formula, Brownian probability and moment facts, and preterminal laws/measurability are explicit remaining inputs. The statement applies along arbitrary preterminal sequences approaching one. It does not establish an exact limiting slope or unconditional full formalization of those physical and cited results.

The complete main dependency graph has 44 proof sources and 74 named audit declarations using only `propext`, `Classical.choice`, and `Quot.sound`; the 19 new proof sources add 34 named checks. The previous standalone inverse-flow wedge source is also preserved and separate from this count.

[Paper](../sk-pankov-sharp-zero-temp-endpoint-order-linear-pseudogap.pdf) · [Exact full audit](native-audit-full-endpoint.json) · [Build order](BUILD-ORDER.txt) · [SHA-256 pins](SHA256SUMS)

## Replay

Use the pinned Lean 4.24.0 toolchain and Mathlib lockfile. From this directory:

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER.txt; lean AuditSKPankovAllEndpoint74.lean'
```

Earlier audits: [endpoint cuts](native-audit-endpoint-cuts.json), [actual inverse-density limit](native-audit-terminal-r2.json).
