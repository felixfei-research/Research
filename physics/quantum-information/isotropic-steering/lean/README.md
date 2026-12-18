# Isotropic steering: projected two-column Gram penalty

This Lean development formalizes the two-column case of the selected-pair volume penalty used immediately after Eq. (3) in Part IX, Section 2 of [the manuscript](https://github.com/felixfei-research/Research/blob/74e898fce9d9dc5b9ed8a9207f31d4c97dce46be/physics/quantum-information/isotropic-steering/gaussian-maxima.md) (proof blob `a9170a9914b658e074edc28a27fa1c06ee588d11`).

For two unit vectors in a complex inner product space, the real part of the Gram determinant after any contractive linear map is at most one minus the squared modulus of their inner product. The proof computes the determinant, proves invariance under subtraction of a multiple of the first column vector, and contracts the resulting orthogonal residual without division. It covers orthogonal projections regarded as contractive linear maps, including degenerate projected pairs. Larger Gram determinants, sampling, and the steering conclusions are not formalized here.

With the pinned Lean toolchain, run `lake exe cache get`, then `bash verify.sh`.
