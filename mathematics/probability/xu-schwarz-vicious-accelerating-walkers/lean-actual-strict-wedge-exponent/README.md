# Strict wedge-opening comparison for the Xu–Schwarz persistence exponent

This Lean companion formalizes the strict decreasing clause of Theorem 2 in [the manuscript](https://github.com/felixfei-research/Research/blob/bf546e2d92ea1b36f0189b798625f6e3f4be39f6/mathematics/probability/xu-schwarz-vicious-accelerating-walkers/proof.md), proof blob `60b398ffdd232c5285cfaf72408114869cda3c97`. Aligned openings in the interval (0, π) are parameterized by the positive slope tan(opening/2) of the upper boundary.

`XuLargeN.actual_wedge_exponent_strict_decrease` compares the time-one killed kinetic Ornstein–Uhlenbeck laws driven by the same two Brownian coordinates. For an open set of initial phase states, an explicitly constructed controlled path stays in the larger wedge, leaves the smaller wedge, and returns to its interior by time one. Exact Volterra formulas and uniform path stability give positive probability of this event from generic independent Brownian tube support. Comparing the two actual killed payoffs and pairing with the smaller wedge's left measure gives strict ordering of the persistence exponents.

The inputs are generic Brownian support and continuity of the driving paths, the larger wedge's positive principal right amplitude, the smaller wedge's full-support principal left measure, their time-one eigen-identities for these actual killed kernels, and the stated integrability needed to pair them. The strict wedge-only event and strict comparison are conclusions, not inputs. This supplement does not construct the principal eigenobjects or prove Theorem 1, opening continuity, or the small-opening asymptotics.

## Replay

Use Lean 4.24.0, the prepared locked package builds, and the official Research checkout matching the six exact providers in `PROVIDERS.tsv`, pinned in the linked manuscript revision. Run:

```sh
./verify.sh /path/to/official/Research /path/to/prepared/.lake/packages
```

Set `LEAN` to an absolute path if the pinned compiler is not on PATH. The verifier builds the six unchanged provider modules and six additive modules in an isolated temporary directory, checks source and dependency pins, and verifies the exact terminal theorem's standard axioms. It does not install or update dependencies.
