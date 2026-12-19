# Local failure of the granular HCS entropy in the third-moment norm

`GranularLocal.local_granular_third_moment_S2` formalizes the arbitrary-neighborhood assertion (S2) in Part II of [the manuscript](https://github.com/felixfei-research/Research/blob/6dbb9393e2b02c6678c1f2efd236044c64ff55db/physics/statistical-mechanics/granular-hcs-relative-entropy/proof.md#part-ii-local-failure-of-the-granular-hcs-entropy-in-the-third-moment-norm). For each positive neighborhood size it selects positive smooth radial data equal to the HCS outside a compact set, with the same mass, zero momentum and quadratic energy, and both the weighted third-moment distance and relative entropy strictly below the specified size. The positive lower right entropy slope follows in the original instantaneous-temperature rescaling.

The proof constructs the finite repaired shell, establishes its exact third-weight budget, derives convergence of relative entropy from the logarithmic envelope and the weighted second-moment convergence, and proves a quadratic entropy bound for the compact seed. It reuses [the preceding repaired-shell and weak-history proof](../lean-repaired-shell-dini/README.md) for the collision-plus-cooling slope. It also proves a third-weight Lipschitz bound for the cooling coefficient.

The given inputs are the manuscript's positive smooth HCS and compact zero-mass/energy seed with the first-order drift signal and (S4) stationary production estimate, the shell drift integration-by-parts bound, and the matching local weak history furnished by the cited inelastic evolution theory. It does not construct the HCS, the seed bumps or the PDE solution theory, and does not address Parts I or III.

Use Lean 4.24.0 and the checked dependency revisions. The verifier reads the unchanged preceding Part II modules from their own directory, checking their exact Git blob IDs and building in a temporary directory.

```sh
bash verify.sh /path/to/pinned/.lake/packages ../lean-repaired-shell-dini
```
