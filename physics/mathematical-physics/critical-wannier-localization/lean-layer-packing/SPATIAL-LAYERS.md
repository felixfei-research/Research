# Spatial and level deletion for a coordinate-aligned stack

This verifies the spatial-to-level deletion equivalence in Theorem B for integer height depending on the third coordinate on the actual nearest-neighbour graph of ℤ³. Density is uniform over all translates of lattice cubes and intervals. The reverse implication uses all L² vertical lines in a cube and separate bad-interval deletion points on each line; the forward implication uses the full planar product of the sparse level set. It does not formalize the Roe K-class, topological height construction, continuum or basis conclusions.

Use the existing pinned `WannierLayers` project. After `lake build`, run `lake env lean -o .lake/build/lib/lean/WannierSpatialLayers.olean WannierSpatialLayers.lean` and `lake env lean WannierSpatialAudit.lean`.
