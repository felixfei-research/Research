# Free-plate first minimizer and angular projections

This source-only Lean supplement to the [paper](../chasman-free-plate-isoperimetric.pdf)
verifies the same-volume free-plate Rayleigh inequality and its strict ball
rigidity, relative to an explicit classical separated-spectral input.
It covers every positive tension and every admissible Poisson ratio on
bounded, nonempty regular-open domains of dimension at least two, in the
weak-H² variational graph used in the formalization.

The formal proof constructs the weak derivative graph with genuine L²
membership; proves coercivity, ball Poincaré and positivity of its first
Rayleigh infimum; excludes degree zero and higher-degree separated
first minimizing witnesses; identifies the regular degree-one Bessel
profile; derives both natural boundary moment and shear from minimization;
and proves strict radial density comparison, the centered trial
construction, dilation, translation, and equality only for balls.

The actual first Rayleigh infimum is attained by a normalized mean-zero weak-H² minimizer, with actual first and second distributional derivatives. This uses the verified convex-cell diameter estimate, finite grid means and weak-H¹ compactness, full physical form parallelogram, closed weak graph and energy continuity. See `ChasmanFreePlate.plate_actual_ball_rayleigh_minimizer` and `ChasmanFreePlate.plate_actual_ball_weakH1_subsequence`.

The actual radial mean-zero gradient gap has been proved directly (2(d+2)). Orthogonal transformations of the ball preserve the actual weak-H² domain and physical form; normalized compact Haar integration with bounded weights preserves the true first eigenspace. The unweighted radial projection of a measurable first minimizer has zero L² mass. The trace-weighted component is in the same weak first eigenspace and has measurable degree-one radial profiles; exact matrix-entry orthogonality verifies its pointwise identity on degree-one fields and almost-everywhere idempotence. See `ChasmanFreePlate.plate_actual_ball_first_angular_components`, `ChasmanFreePlate.plate_actual_trace_first_sector` and `ChasmanFreePlate.plate_actual_trace_first_idempotent`.

The classical spectral input
`ChasmanFreePlate.PlateClassicalFirstSectorNoBoundary` supplies an
actual separated first minimizing witness, the radial Neumann bound
in the radial sector, the polar angular-gradient identity in higher
sectors, and the unnormalized regular Bessel ODE representation if
degree one. The nonvanishing of this trace-weighted component (which requires the higher angular gap), the existence of a pure separated first minimizer and its regularity, conventional Sobolev/operator identification, and the full O(d) isotypic decomposition remain external. No full theorem is inferred from the projection identities alone. The
formalization does not assume the new degree-one conclusion or either
natural boundary equation. It does not establish the full conventional
eigenproblem or complete eigenspace decomposition unconditionally.

Key theorem declarations:

- `ChasmanFreePlate.plate_actual_normal_moment_from_regular_degree_one_minimizer`
- `ChasmanFreePlate.plate_classical_first_sector_no_boundary_classification`
- `ChasmanFreePlate.actual_free_plate_equal_volume_relative_classical_sector_no_boundary`

The original independent radial-density result remains in
`ChasmanDensity.lean`, with its original conditional declarations
`ChasmanFreePlate.equal_volume_density_comparison` and
`ChasmanFreePlate.rayleigh_output_of_density`.

## Replay

Use Python 3, Git, the committed Lean 4.24.0 toolchain and Lake lockfile,
and the pinned Mathlib revision
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
From this directory:

```sh
lake exe cache get
python3 replay.py
```

The complete check uses `source-order.txt` (101 modules), not just the
historical single-module Lake default target. The runner verifies all
source and replay-input hashes, checks package revisions and the
source fingerprints of the full dependency closure, and replays each
project module in a new isolated directory. It uses pinned stock cache
objects where available and builds missing objects from the exact
pinned sources in the isolated directory; thirteen commonly missing
stock modules are always rebuilt. The dependency cache must come from
a trusted pinned Mathlib checkout. To avoid all cached package objects,
use `python3 replay.py --source-only-stock`; this can take considerably
longer. The default per-process Lean memory limit is 6144 MB and the
build is sequential. An existing pinned checkout can be supplied via
`--packages PATH`; this is read-only for the runner. See the options
via `python3 replay.py --help`.

`SHA256SUMS` pins source and replay inputs. The checked declarations
are listed in `audited-declarations.tsv`, and `verification.json`
records the native replay scope and versions. All 249 explicit
declaration audits across the native replays use only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The prior 59-module replay verified the complete pinned dependency source and artifact inventory. On 27 December 2026, all 17 minimizer modules were compiled afresh against that exact prior closure: all new object and interface files matched their development compilations byte-for-byte, and the prior 59 project source and compiled object/interface hashes were rechecked before and after. All 2578 prior kernel objects and the 13 surviving dependency interfaces matched the earlier source-verified inventory; 2326 dependency source files and 2565 non-kernel dependency interfaces were no longer present, and thus were not re-read. The 252 available dependency sources were also rechecked. This is a fresh incremental replay, not a simultaneous full-source replay of all 76 modules. The full replay script supports the complete pinned checkout.

All 25 additional angular-projection modules were then compiled afresh against the exact 76-module prior closure: every new object and interface matched its development compilation byte-for-byte, and the prior 76 project source/object/interface hashes were checked again before and after. The same 2578 pinned kernel objects, 13 surviving dependency interfaces and 252 available dependency sources matched the earlier source-verified inventory; 2326 dependency sources and 2565 dependency interfaces were absent and not re-read. The result is incremental replay, not a simultaneous full-source replay of all 101 modules.
