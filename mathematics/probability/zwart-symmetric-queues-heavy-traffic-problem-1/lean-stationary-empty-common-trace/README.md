# Zwart Problem 1: stationary-to-empty heavy-traffic proof on a common trace

This Lean addendum composes Sections 1–3 and Section 4 of the published
manuscript, proof.md blob 9046452b610dc6784cbe4264750083f3ce443c9d.
Its endpoint is ZwartEmpty.zwart_compact_horizon_original_join.

The stationary and empty-start stages use the same stationary probability
laws and the same labeled trace for workload and active queue length.
The stationary reference rate is the one used for the change of measure,
and its uniform collapse is proved at the exact enlarged restart horizon,
not supplied as an input. The launch workload is the scaled workload of
this same trace at zero; the first-zero implication uses its stated
physical workload reflection identity.

The service probability is the actual service-mark pushforward. The
stationary residual law is obtained from the service-length/residual
triangle, normalized by the service mean. Integrability and the identity
e = E[S²]/(2E[S]) are proved by integration, not supplied as a residual-mean
assumption. The theorem concludes empty-start all-real-drift uniform collapse
and convergence of bounded Lipschitz tests of the scaled queue to the
reflected Brownian law with drift −β/e and variance rate 2/e on each
supplied compact-window path codec.

Named inputs are the original Kelly/Campbell and coarse/fine path
estimates, physical workload reflection/initial and endpoint laws,
strong Markov reset, and the independent workload FCLT and metric
identity-time-change bound. It does not construct the stochastic queue,
Kelly's stationary law, a Skorokhod J1 topology, or the workload FCLT.

## Replay

Use exact Lean 4.24.0 and already-prepared packages at the revisions in
lake-manifest.json. ZWART_SOURCES is a colon-separated list of the exact
public provider source directories, and ZWART_OLEANS is the corresponding
list of prepared output directories. Providers.tsv gives all 28 unchanged
Git blobs at public commit 21c140bb7785656b1252affa685c35d8079e2d15.
Build those modules using the existing public packages' verification
instructions; no provider is copied here. The local verifier checks
source hashes and output availability, rebuilds the three local modules
in a new temporary directory, and checks four named standard-axiom
reports. It does not download or rebuild the provider caches.
