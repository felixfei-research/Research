# Critical Hamiltonian nonescape in the Hairer–Mattingly chain

This supplement formalizes the critical escape contradiction in
[Part II, §§5–6](../proof.md#6-every-high-energy-state-contradicts-14),
proof source blob `9fa97b329c345b4a04223bce7c035f00fa0e9c6b` at public
`e021c93dd87760729bbd2f3d5c052eff4ae30065`.

The new main endpoint is `HairerCritical.critical_physical_bath_nonescape`.
It starts with the unscaled finite-chain Hamiltonian equations (1), derives
the state-dependent time, position and momentum scales, and identifies the
actual normalized Hamiltonian (9) and physical bath outputs. The two-end
linear system yields the strictly positive, uniform **clipped** bath
observation (17) at the critical exponent, including a bound on possible
spikes from the same initial weighted norm. This is then incompatible with
escape for a sequence meeting the explicitly supplied Maxwell and transport
conditions. Gaussian product cancellation is performed on the full
rest-state × two-bath law, with both coordinate observations of that law.
The bounded characteristic tests use the given in-probability translation
defect; no unbounded moment convergence is assumed.

Inputs to the contradiction are the product-Maxwell approximation (7),
characteristic invariance (12), and the bath translation in probability
(13), plus measurability and actual Hamiltonian trajectories. The package
does not construct the Brownian-driven Gibbs semigroup or derive (7), (12),
or (13) from it. It is not a proof of the unconditional critical stochastic
operator-norm gap or the spectral claims of the paper.

Three previously published Lean inputs and their exact Git blob hashes are
listed in `PUBLIC-DEPENDENCIES.tsv`. They are not copied. With the pinned
Lean 4.24.0 and prepared matching Mathlib cache, run:

```sh
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages ..
```

The verifier checks toolchain, dependencies and source hashes, compiles
the named providers and this supplement in isolated temporary storage, and
prints the endpoint statements and their axiom closures.
