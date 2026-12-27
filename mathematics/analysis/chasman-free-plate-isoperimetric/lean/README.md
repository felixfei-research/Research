# Free-plate isoperimetric inequality and complete first weak eigenspace

This source-only Lean supplement to the [paper](../chasman-free-plate-isoperimetric.pdf)
proves both parts of the paper's main theorem in the actual weak-H²
variational realization. No separated-spectral witness, angular-mode
assumption, radial regularity input, or boundary equation is assumed.

For every dimension $d\ge 2$, every positive tension and every Poisson ratio
$-1/(d-1)<\sigma<1$, the actual mean-zero free-plate Rayleigh infimum on a
bounded, nonempty regular-open domain is at most that of its equal-volume
ball. Equality holds precisely for a translated ball. On the origin unit
ball the entire actual first weak eigenspace, including zero, consists
exactly of coordinate functions of degree-one angular type sharing a single
explicit regular Bessel radial profile, with unique arbitrary real
coefficients.

The weak graph has genuine L² first and second distributional derivatives
and the physical free-boundary energy. The proof establishes attainment of
the ball infimum, actual radial and higher angular exclusion, the nonzero
degree-one Haar projection, and annular distribution equations for its
Helmholtz and modified Helmholtz factors. Weighted radial L² excludes
singular Bessel branches, including in dimension two. The natural moment
and shear follow from the weak minimizer, after which the radial comparison
and centering, dilation, translation and equality arguments give the
unconditional isoperimetric result. The entire angular projection, common
profile for every diagonal component, arbitrary unnormalized weak members,
both span inclusions and coefficient uniqueness are proved separately.

Key theorem declarations:

- [`actual_free_plate_equal_volume_unconditional`](ChasmanActualFirstRegularBallMode.lean)
- [`plate_actual_entire_first_eigenspace_iff`](ChasmanActualFirstEigenspaceComplete.lean)
- [`actual_free_plate_isoperimetric_and_first_eigenspace`](ChasmanActualFirstEigenspaceBasis.lean)

These statements are in the literal weak-H² Rayleigh graph of the
formalization. The combined statement covers equal-volume comparison at
arbitrary radius and states the eigenspace on the normalized unit ball.
It does not separately establish an equivalence with a classical operator
domain or a strong PDE boundary-value realization, nor a general isotypic
decomposition of all higher eigenspaces. The quotient is mean-zero: on a
disconnected domain it need not be the first nonzero spectral eigenvalue.

## Replay

Use Python 3, Git, the committed Lean 4.24.0 toolchain and Lake lockfile,
and the pinned Mathlib revision
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.
From this directory:

```sh
lake exe cache get
python3 replay.py
```

The complete check uses `source-order.txt` (146 modules), not the historical
single-module Lake default target. The runner verifies all source and
replay-input hashes, package revisions and source fingerprints of the
2613 pinned package dependencies. It checks 377 explicitly audited
declarations against the standard axioms `Classical.choice`, `Quot.sound`
and `propext`. The isolated replay uses trusted pinned cached stock
objects where available and builds missing objects from their exact pinned
sources; 48 stock dependencies are always rebuilt. For a full stock
source build, use `python3 replay.py --source-only-stock`; it can take
considerably longer. The default per-process Lean memory limit is 6144 MB.
An existing pinned checkout can be supplied via `--packages PATH`; it is
read-only for the runner. See `python3 replay.py --help`.

`SHA256SUMS` pins source and replay inputs, `audited-declarations.tsv`
lists the explicit audit statements and `verification.json` records the
native incremental replay evidence and versions.

The earlier 59-module result was checked with a complete pinned dependency
inventory. The subsequent native replays added 17, 25, 18, 8, 13 and 6
project modules in isolated incremental batches. Each new batch compiled
successfully against its exact prior kernel closure and matched the new
development object/interface hashes. The prior native closure was checked
before and after each new batch; 2326 older package source files and 2565
older dependency interfaces were unavailable and not re-read in the
incremental evidence. All 45 project members added since the 101-module
snapshot and all 35 new stock dependencies have additionally been
independently rehashed from the actual fresh source/object/interface/log
files. The aggregate 146/377 refers to these incrementally verified
sources, not to a claimed new simultaneous full-source run of the complete
portable bundle. The portable `replay.py` checks the full pinned closure
when run with the complete checkout.
