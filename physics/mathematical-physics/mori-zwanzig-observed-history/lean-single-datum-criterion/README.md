# The single-datum criterion with finite observations

For a contractive strongly continuous semigroup on a complex Hilbert space
and a finite-dimensional orthogonal observation, this Lean proof verifies
the three-way equivalence in Theorem 4 of [the manuscript](../proof.md).
It constructs the actual finite-window feedback family and uses the
original closed generator and the actual closure of its observed
component. The strong limits are in the complex Bochner space
(L^2((0,T);E)); the (W^{1,1}) representative vanishing at zero is
expressed directly as the Bochner primitive of an (L^1) function.

The theorem also verifies the automatic strong limit from one bounded
diverging primitive sequence, and the bounded-subsequence criterion for an
(L^2) Dyson output, with convergence of the full unintegrated family to
that output. In the original Dyson equation an arbitrary (L^1) time
force is replaced, without changing its graph or convolution on the
window, by its zero extension. No weak-limit or differentiability result
for that force is supplied as an extra premise.

The formal statement is restricted to finite observations and
‖U(t)‖ ≤ 1 for t ≥ 0; it does not assert arbitrary observation
spaces or exponential semigroup growth. The primitive-recovery estimates
after Theorem 4 and the reduced maximal-accretive operator formulation are
not included.

`UPSTREAM.tsv` identifies the unchanged predecessor files by Git blob in
the official `felixfei-research/Research` checkout at
`a20ccfb692261859d4823d8432a232bf6c221528`. With Lean 4.24.0 and prepared
dependency packages at `DEPENDENCIES.txt`:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh \
  /absolute/path/to/official/mori-zwanzig-observed-history \
  /absolute/path/to/.lake/packages
```

The default rebuilds the imported local closure serially in disposable
scratch. To reuse already independently built predecessor artifacts,
supply their colon-separated roots in `MZ_PREBUILT_PATH`; the runner
still checks all predecessor source hashes, rebuilds the new modules,
and checks the statement and axioms. It fetches nothing and modifies
neither checkout nor package cache.
