# Baran metric on the complex Hermitian density body

This Lean supplement verifies the complex Hermitian density-matrix formula in Section 7, Eq. (2), of [the manuscript](https://github.com/felixfei-research/Research/blob/e9d02e7ef195fa1853ce371d669a64f8a73ccfe9/mathematics/approximation-and-potential-theory/baran-jordan-classification/classification.md). For positive-definite trace-one ρ and traceless Hermitian V, it constructs the unique Hermitian symmetric logarithmic derivative A, proves δ(ρ;V)² = Re Tr(VA), and gives a positive-probability complete spectral measurement with exactly that Fisher value.

The theorem takes the angular ellipse characterization of Burns–Levenberg–Ma‘u–Révész, Theorem 4.1 as cited in the manuscript, and the nonnegativity and positive homogeneity of the pseudometric in its velocity as external inputs. Both directions of the matrix ellipse test are derived on the actual positive-semidefinite trace-one slice. This supplement does not establish the cited pluripotential theorem or the general Jordan recognition implications.

With prepared Lean and Mathlib artifacts at the revisions listed in `DEPENDENCIES.txt`, run `./verify.sh /path/to/.lake/packages`. The entry point is `MatrixBaran.matrix_Baran_Eq2`; the verification script prints its statement and kernel axiom dependencies.
