# The layer-height packing and deletion criterion

This verifies the equivalence in equation (5) of Theorem B of *Critical Wannier localization at full density and sparse topological obstructions*. For integer layer heights and a fixed integer oscillation threshold, uniform sublinear disjoint bad-interval packing is equivalent to sparse deletion of levels leaving bounded oscillation on every undeleted interval. The proof uses a maximal disjoint family of inclusion-minimal bad intervals and deletes both endpoints. At most two selected intervals meet a test window without lying wholly inside it. No Roe-algebra, topological index, physical height construction, or Wannier-basis theorem is asserted here.

With the locked dependencies run `lake build` and `lake env lean Verify.lean`.
