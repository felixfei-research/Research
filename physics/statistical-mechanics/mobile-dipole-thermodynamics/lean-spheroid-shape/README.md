# Strict spheroidal shape dependence in an axial field

This verifies the large-field, reduced-model conclusion of §8 in [the mobile-dipole manuscript](../proof.md). For a fixed density and an axial field, a spheroid with larger axial-to-equatorial aspect ratio has strictly lower reduced free energy at all sufficiently large field strengths. The same threshold works for all spheroid aspect ratios. The proof uses the manuscript's finite-cost positive moment along the axis, supplied as a feasible vector, and the stated closed convex local cost and half-turn symmetry. It proves alignment and nonzero polarization of the minimizing moment rather than assuming them.

Both diagonal demagnetizing factors are the actual improper integrals of Eq. (21). The axial factor depends only on the aspect ratio, decreases strictly, and tends to zero as the aspect ratio tends to infinity. The two equal transverse factors sum with the axial factor to one. This does not establish the classical Newton projection identity, the microscopic thermodynamic limit, or the simultaneous microscopic needle limit. It does not claim an off-axis comparison or derive the separate all-field continuum polarization result from the microscopic orientation flow.

With Lean 4.24.0 and the prepared compiled dependency checkouts pinned in `DEPENDENCIES.txt`, run:

```sh
./verify.sh /path/to/.lake/packages
```

The runner also checks and compiles the exact existing `../lean/EllipsoidTrace.lean` and the `../lean-ellipsoid-response/` input sources. In a standalone copy, supply those existing source directories with `DIPOLE_TRACE_DIR` and `DIPOLE_RESPONSE_DIR`. It uses an isolated build directory and does not download dependencies.
