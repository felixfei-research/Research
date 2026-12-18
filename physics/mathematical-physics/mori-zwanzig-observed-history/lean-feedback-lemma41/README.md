# Auxiliary graph feedback evolution with finite-dimensional observations

This Lean supplement verifies the finite-dimensional observation-space case of the unfiltered auxiliary feedback evolution of §4.1: equations (H.1)–(H.3). The ambient Hilbert space and hidden subspace may be infinite-dimensional. It constructs the strongly continuous contraction semigroup on the orthogonal state space and the bounded linear forcing maps. For every orthogonal initial state and square-integrable input, it gives a unique integrated solution in the original generator graph, a continuous graph-norm history, and the stated energy and operator-norm estimates. The finite-prefix theorem gives equality of the state and almost-everywhere equality of the readout whenever the inputs agree on that prefix.

Inputs are represented by square-integrable functions on the real line; only their restriction to positive time is used. A finite-horizon input can be extended by zero. The separate uniqueness statement concerns histories defined on the positive half-line. The case of an infinite-dimensional observation space, the closed observed equation (H.4) in §4.2, and the later integrated identity are not part of this supplement.

## Replay

Use Lean 4.24.0 and the Mathlib cache at the revision checked by the runner, using the exact lock from the [P.12 graph supplement](https://github.com/felixfei-research/Research/tree/bb80d4f1a58561e33d6f617cab8c2071b0ef536e/physics/mathematical-physics/mori-zwanzig-observed-history/lean-p12-graph). The other prerequisite is the [P.12 universal addendum](https://github.com/felixfei-research/Research/tree/34be3132f06224f3d50601fc87c313b6472fa5fa/physics/mathematical-physics/mori-zwanzig-observed-history/lean-p12-universal). Follow their replay instructions with a compatible prepared cache. Set `P12_BASE_SOURCE` and `P12_UNIVERSAL_SOURCE` to the respective immutable source directories, and `P12_BASE_OLEANS` and `P12_UNIVERSAL_OLEANS` to the separate output directories from those replays. Set `LEAN_BIN` and `MATHLIB_PACKAGES` as in the base instructions. Then run:

```bash
./replay-feedback.sh
```

The verifier prints the main signatures and their axiom dependencies. The runner builds only this supplement in an isolated temporary directory and does not modify prerequisite outputs.
