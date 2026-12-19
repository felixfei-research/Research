# The unrestricted labelled sampled-ball limit

For the complete-graph Gibbs tree and the PWIT weighted forest of
[the manuscript](https://github.com/felixfei-research/Research/blob/0ddc108ab25086f6507067edc382fa4acf3f5397/mathematics/probability/makowiec-critical-disorder-spanning-tree-local-limit/proof.tex)
(source blob `0730bfbd3194bf9117b1aad82163738115dbeea3`), the endpoint
`MakWindow.actual_sampled_ball_from_eq3` proves convergence of bounded,
continuous-in-labels tests of the actual labelled sampled induced ball,
at every fixed radius. The root is retained in the common chart even
when the ball is edgeless. Invariant tests give the interpretation
without arbitrary chart vertex names.

This reuses the checked finite marked-window and regularized diagonal
Eq. (3) interfaces. Their proof and their original primitive/classical
law premises are in the earlier joint-window package. It proves the
crosswalk from the finite-window optional slots to the literal physical
edge marks and the anchoring of the common labels. It establishes both
coefficients in Eq. (4), bounds the expected finite root degree, proves
the PWIT root degree bound and vanishing long marked incidence from
the capped finite-window tests, and proves the two-law nested cut
selection and exact agreement of the labelled induced sampled balls.
Primitive coordinate/law measurability, the ordinary unmarked finite
conductance tail and doubled-window size estimates, uniform-root
expectation identities, and marked mass transport remain explicit.
The incorporation of already-proved Eq. (3) and the finite-window
limit is explicit, not a new direct construction of the original
iid/Poisson coupling or the weighted forest from raw probability
spaces. No quenched claim. The earlier finite-window joint test and
the unrestricted sampled-ball test here are separate; a simultaneous
test of both output objects is not asserted here.

## Replay

Use Lean 4.24.0 and the prepared pinned cache, then run
`bash verify-sampled.sh /path/to/.lake/packages`. The additional
arguments select joint-window, wired-transfer and vertex-resolvent
source providers; defaults use the corresponding project siblings.
The exact joint-window source manifest is required (SHA-256 is
checked), along with the existing exact public wired and vertex
provider sources. The wrapper compiles into a private temporary
directory and does not mutate any provider checkout or cache.
The final native audit checked all four named statements with
`propext`, `Classical.choice`, `Quot.sound` only. A fresh whole-wrapper
run is a separate reproduction step.
