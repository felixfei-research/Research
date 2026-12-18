# The printed room-and-passage Jordan geometry

This Lean development proves the geometric half of [A Minkowski-measurable Jordan drum with no second Weyl coefficient](https://github.com/felixfei-research/Research/blob/f564435603025748e0dd50d060536639fc8f3b09/mathematics/analysis/minkowski-measurable-jordan-drum-no-second-weyl-coefficient/proof.md), specifically the actual construction in “Spray and placement” and the boundary and tube estimates.

`EndoJordan.jordan_geometry_all_D` supplies the printed integer growth exponent q for every 1 < D < 2. It holds for every block schedule of the allowed height-one generators: widths 1 and 3/2, or two widths 5/4. The printed number and scale of rooms in each block, within-block horizontal and vertical passages, and the inter-block corridor dimensions and position are used. The assembly is open and connected, with compact closure. Its boundary is the exact image of a continuous injective map from the circle. It is built as the exposed finite polygon traces, through the actual shared windows, joined at a unique terminal point. In the Euclidean metric the boundary has Hausdorff dimension exactly 1.

Actual two-dimensional Lebesgue volumes of the interior and full Euclidean distance-to-boundary tubes, multiplied by ε^(D−2), converge to the same strictly positive finite limit as ε → 0 from above. Both tube exponents are D. The proof uses the exact matched pair tube, the summable room-window and passage error, and the actual exterior cover with an exponent strictly larger than 2−D.

This package does **not** transfer the disconnected room-spray counting limits to the connected Dirichlet spectrum or prove the full article. It reuses only the exact frozen modules listed in `PUBLIC-DEPENDENCIES.tsv` from the separate room-spray supplement; none of those public files is copied into this package or modified.

## Replay with prepared dependencies

Use Lean 4.24.0 (compiler commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and the prepared, compiled package checkouts from the nine revisions in the pinned room-spray lock (Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`). Point `ENDO_PUBLIC_CHECKOUT` at a local Git checkout containing immutable public commit `f564435603025748e0dd50d060536639fc8f3b09`, and `ENDO_PACKAGES_DIR` at the prepared package directory. Run:

```sh
ENDO_PUBLIC_CHECKOUT=/path/to/Research ENDO_PACKAGES_DIR=/path/to/packages bash verify-jordan-geometry.sh
```

The runner verifies the input blobs and all nine pinned package revisions, compiles only the listed source closure serially in scratch, and checks the nine named axiom reports. It does not run Lake, download dependencies, or modify the supplied checkouts. The author checked the exact source modules incrementally and the terminal audit; a fresh clean replay is a separate check.
