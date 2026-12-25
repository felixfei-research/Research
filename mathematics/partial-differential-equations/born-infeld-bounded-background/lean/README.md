# The axial cancellation, saturated dipole threshold and defect estimates

Lean verification of the corresponding proof steps in [the audited manuscript](https://github.com/felixfei-research/Research/blob/388a4b8a79a8874d53d84ff2ec92392d08b93082/mathematics/partial-differential-equations/born-infeld-bounded-background/manuscript.tex).

Verifies the actual axial quadratic/quartic gap, inverse-square-root cancellation, conical cap gap and matching derivative, bounded divergence estimate and integrability of the angular weight for all dimensions at least three. The actual Born–Infeld kinetic density and displacement satisfy the integrated supporting-plane estimate, preservation of the unique baseline minimizer by saturation, and the resulting contradiction with an overloaded weak equation. The descent implication of a positive left scaling derivative, mollifier defect identity, off-axis bound, alignment and no-atom implication are also verified.

The global cap extension, smooth-distributional source identity and endpoint charge flux, physically admissible weak tests and minimization, and full measure convergence and identification rely on the analytic manuscript. The computation of the actual left scaling derivative is external. This does not constitute the full PDE nonexistence or concentration theorem.

Replay using Lean 4.24.0 and Mathlib at revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`:

```sh
lake env lean -o BornInfeldAxialCap.olean BornInfeldAxialCap.lean
lake env lean -o BornInfeldCapClosure.olean BornInfeldCapClosure.lean
lake env lean -o BornInfeldVariationalThreshold.olean BornInfeldVariationalThreshold.lean
lake env lean -o BornInfeldMollifiedDefect.olean BornInfeldMollifiedDefect.lean
```

[Verified statements and exact source hashes](native-audit.json).
