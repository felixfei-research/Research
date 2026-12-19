# Lean: real-analytic pressure for the repulsive Bose–Hubbard chain

Formalization of the analytic pressure conclusion in the [manuscript](https://github.com/felixfei-research/Research/blob/f83b3f7ea527c4cc19d76d4c029223bf5e3644ec/physics/statistical-mechanics/bose-hubbard-chain-all-temperatures/proof.md#bulk-limits-and-analytic-pressure). The common open/cyclic thermodynamic pressure is real analytic at every point with β, U, J > 0 and real μ. The main endpoint is `BoseTransfer.actual_bose_common_analytic_pressure`.

The proof complexifies the actual occupation-ladder history kernel in the coordinates βU, βμ, and √(βJ). It proves finite-cutoff holomorphy and exact agreement with the real cutoff operator, a fixed real Hilbert–Schmidt envelope on a complex neighborhood, and a cutoff-difference estimate that gives almost-everywhere uniform convergence. It identifies the real zero-charge spectral operator with the specialization of the complexified limit. The profile in the original four real parameters is then obtained by composing the positive square-root and logarithm branches.

The named independent inputs beyond the [common-pressure supplement](https://github.com/felixfei-research/Research/tree/f83b3f7ea527c4cc19d76d4c029223bf5e3644ec/physics/statistical-mechanics/bose-hubbard-chain-all-temperatures/lean-actual-common-pressure) are dominated Banach-valued Cauchy holomorphy in L² and simple isolated Perron eigenvalue perturbation. The earlier physical heat-limit and generic operator assumptions used for common pressure are retained. This does not establish the infinite-volume Gibbs state or clustering.

## Replay

Set `MATHLIB_ROOT` to the pinned prepared Mathlib checkout, optionally `LEAN_PACKAGES_DIR`, and `BOSE_PROVIDER_ROOT` to the paper directory at the linked public revision. Run `./verify`. The tool validates each input Git blob and compiles the exact previously published dependencies and this addendum in a disposable directory.
