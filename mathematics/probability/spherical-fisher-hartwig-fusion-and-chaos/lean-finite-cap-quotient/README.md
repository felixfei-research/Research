# Lean: exact finite spherical Fisher–Hartwig cap quotient

This supplements Eq. (5) of [the manuscript](../proof.md). It proves the finite normalized spherical Vandermonde moment quotient, from the actual quarter-chord insertion and cap, for positive particle count, finitely many distinct microscopic locations and individual real charges in `[0,2)`. The exact location prefactor multiplies the determinant of the capped radial Gram compression; `SphericalFH.exact_spherical_eq5_one_add` expresses this as the determinant of identity plus the compressed difference, and `SphericalFH.exact_spherical_eq5_distinct` gives the equivalent normalized Gram form.

The proof checks the stereographic chart and microscopic rescaling, finite Andréief expansion, positive cap normalizers, and absolute integrability of all required moments. Lean's total arithmetic assigns a value at each singular location (a finite Lebesgue-null set in the chart). The base probability expectation is represented by the spherical Gaussian-free Vandermonde weight divided by its normalization in the chart. This supplement does not prove Eq. (4), asymptotic fusion or the chaos statements.

The elementary Andréief expansion in `GramIdentity.lean` and the angular integration adaptation in `CapGram.lean` reuse work from the same repository's [finite Ginibre wall formalization](https://github.com/felixfei-research/Research/blob/e5aeca4f9f03a7e03acff41242a55069a88fa81e/mathematics/probability/fully-collapsed-ginibre-wall/lean-exact-wall-probability/GinibreWall.lean).

## Replay

Use an already prepared, trusted Lean 4.24.0 build cache matching the nine packages and revisions in `lake-manifest.json`. Run `LEAN_PACKAGES=/path/to/.lake/packages LEAN_BIN=/path/to/lean bash verify.sh`. The script checks the compiler and tracked dependency revisions, verifies the package checksums, compiles these sources serially in an isolated temporary directory, and checks both named theorem signatures and their axiom reports. It neither installs dependencies nor writes to the prepared cache.
