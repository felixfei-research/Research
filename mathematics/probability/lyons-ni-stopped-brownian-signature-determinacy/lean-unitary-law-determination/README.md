# Determination by unitary matrix developments

This Lean supplement closes the unitary-transform separation and
law-determination step of the [Lyons–Ni paper](../proof.tex) for the
published entire projective group-like tensor state. It is not a
formalization of the stopped-Brownian reference construction.

* `LyonsTransport.signature_law_determined_by_developments`: finite Borel
  measures on that state are equal whenever all finite skew-Hermitian
  matrix developments have the same expected entries. The proof constructs
  actual unitary developments, verifies multiplication via the tensor
  generators and the exact absolutely summable shuffle reindexing, and
  uses countably many actual evaluations to separate signatures.
* `LyonsTransport.published_reference_analytic_law_determination`: for two
  probability laws, individually integrable word coordinates and equality
  of all expected words imply equality of laws if the **reference** law's
  actual developments, for each finite skew-Hermitian tuple, are
  represented by L²-analytic entry maps on a connected open complex domain
  containing 0 and 1. An analytic strip around the real axis is sufficient.
  The competing law requires no analyticity, no exponential moment, and no
  positive radius of convergence of its expected tensor series.

The projective seminorms and the integer-radius absolute word metrics
are compared in both directions, and the induced Borel space is verified
to be the measurable word space restricted to the entire group-like
states. No stopped Brownian lift, stochastic matrix development, or
reference L² strip estimate is proved by this supplement.

## Verification

Run `bash verify-law-determination.sh` with Lean 4.24.0, Git and Python 3.
Set `LYONS_PUBLIC_CHECKOUT` to a Git checkout containing public revision
`76b8736f1d5ea007e445a5637d63eb982ca035a9`, and `LYONS_PACKAGES_DIR` to
a prepared directory of the nine pinned dependency Git checkouts with
compiled `.lake/build/lib/lean` files. The verifier checks the exact
compiler revision, all fifteen source hashes from the public
dependency manifest, and every package revision before compiling in
disposable scratch. No old proof sources are copied into this published
supplement. The verifier neither downloads dependencies nor modifies
either checkout or the prepared cache.
