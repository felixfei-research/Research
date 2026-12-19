# The scalar quantum-dot comparison on a (C^2) domain

`QuantumDotC2.conformal_exhaustion_c2_scalar_inequality` formalizes the non-strict scalar comparison in [the (C^2) part of the proof](https://github.com/felixfei-research/Research/blob/204acd4e60956ae58cb13ce235a58b9d1d57d3f3/physics/mathematical-physics/simply-connected-quantum-dot-faber-krahn/proof.md#the-c2-case). It proves convergence of the scalar bottoms for the conformal exhaustion and its area-matched disks, and the resulting inequality `μΩ(a) ≥ μD(a)` for (a>0) in the stated chart setting.

The proof uses the actual scalar Rayleigh quotient with the squared `∂̄`, trace and bulk norms over one pulled-back trial class. It constructs the exhaustion radii, proves the analytic derivative and injectivity of the dilated chart, obtains uniform and relative control of the conformal weights on the closed disk, and proves convergence of the area and matching radius. The original graph infimum is compared to the common (H^1) trial infimum through the three separate conformal integral identities and the presence of a minimizing (H^1) mode. No convergence of graph domains or eigenfunctions is assumed.

The classical input comprises the Kellogg–Warschawski regularity and injectivity of the conformal map, the conformal Sobolev change-of-variables and trace identities, existence of the scalar minimizing mode in the (H^1) trial class, and the preceding [smooth-domain scalar comparison](../lean-smooth-scalar-comparison/README.md) on the exhaustion. This package does not construct the Sobolev trace map, the scalar operator or those classical inputs. It does not establish (C^2) equality rigidity, boundary nonvanishing, or the Dirac-operator conclusion.

Use Lean 4.24.0 and the package revisions in `lake-manifest.json`.

```sh
bash verify.sh /path/to/pinned/.lake/packages
```
