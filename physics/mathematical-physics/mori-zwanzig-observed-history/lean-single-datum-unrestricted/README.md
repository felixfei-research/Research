# Exact single-datum criterion on an arbitrary closed observation space

This supplement formalizes Theorem 4 in [§4.3 of the manuscript](https://github.com/felixfei-research/Research/blob/f0657509db04b00d0374c2af9c4bdb34666e8c79/physics/mathematical-physics/mori-zwanzig-observed-history/proof.md#43-resolvents-and-the-exact-single-datum-test), with the contractive normalization and the printed closability of the actual observed part of the original generator. An arbitrary closed hidden subspace determines the observation space as its orthogonal complement; no finite-dimensionality, separability or hidden-generator assumption is made. The conclusion is for every positive finite horizon and every hidden initial state.

The actual causal feedback readouts yield the finite-window resolvent identities, commutation with time integration and strong convergence of the scaled resolvent on the Bochner L² time-history space. The original Bochner-Dyson equation uses the actual observed graph closure. Existence is equivalent to the one-friction range test with an L¹ primitive vanishing at zero, and to strong convergence to such a primitive. One bounded diverging primitive sequence already implies strong convergence of the full family. For L² output, boundedness of one diverging unintegrated sequence characterizes existence, and the full family converges to that output. The L¹ representative is an actual Bochner primitive (the zero-initial W¹,¹ representative), not a pointwise differentiability assumption.

This does not formalize the separate maximal-accretive reduced-operator assertion, the subsequent primitive-recovery estimate, §4.4, or the whole paper. A finite-dimensional predecessor remains unchanged.

## Prepared replay

Prepare exact [unrestricted H.4–H.5 and its H.1–H.3 and legacy providers](https://github.com/felixfei-research/Research/tree/338d528f166cc6bca91eb287eab470e293e80211/physics/mathematical-physics/mori-zwanzig-observed-history/lean-observed-unrestricted), retaining those compiled modules in separate local output directories. Follow the same exact Lean 4.24.0 and package lock setup; paths are read-only. Set:

- `MZSD_PUBLIC_ROOT`: exact public Research source tree.
- `MZSD_PROVIDER_OLEANS`: colon-separated output directories containing unrestricted H.4/H.5, unrestricted H.1–3 and all their verified provider outputs.
- `MZSD_PACKAGES_DIR`: prepared exact nine-package dependency cache.
- `MZSD_LEAN`: optional absolute Lean executable (default `lean`).

Run `bash verify.sh`. It checks predecessor source hashes and lock pins, compiles the new source and named statement/axiom audit in disposable scratch, and does not download or modify any prepared sources or packages. It does not rebuild or certify provenance of the prepared provider binaries.
