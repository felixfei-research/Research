# Joint finite-cost-window limit for the complete-graph Gibbs tree

This Lean formalization treats the fixed finite cost-cutoff and hop-radius
labelled observation in the theorem of [the published manuscript](https://github.com/felixfei-research/Research/blob/0ddc108ab25086f6507067edc382fa4acf3f5397/mathematics/probability/makowiec-critical-disorder-spanning-tree-local-limit/proof.tex)
(source blob `0730bfbd3194bf9117b1aad82163738115dbeea3`). The checked endpoint
`MakWindow.actual_joint_window_primitive_environment` concerns the actual
complete-graph and PWIT observed cost labels and simultaneous spanning
tree/forest edge marks. The result is convergence of expectations for every
bounded test continuous in the label coordinates at each discrete shape
and marking. The common chart labels the edges injectively; tests invariant
under relabelling in particular apply to the rooted, unnamed window.
All presence and absence patterns are included. The window radius and
threshold are those of the selected observation in an exhausting schedule;
the same-threshold doubled radius is used only in estimates.

The theorem exposes external probability-law interfaces: an a.e.
unmarked chart coupling, finite and Poisson root moment bounds,
finite-uniform-root identities, explicit mass-transport equalities
(on the specified nonnegative physical transports), and the classical
conditional transfer-current inclusion-minor laws for the Gibbs tree and
wired forest. Hypotheses also include primitive environment measurability,
the countable cutoff non-atom conditions and summability of the PWIT
conductances. The cited reference mechanisms for these interfaces are
Aldous–Steele's mean-(n) exponential complete-graph/PWIT local limit and
the Skorokhod representation, iid uniform and rate-one Poisson root
moments, the unimodular mass-transport principle (Aldous–Lyons), and the
classical transfer-current theorem and wired forest exhaustion
(Burton–Pemantle; Benjamini–Lyons–Peres–Schramm). The wrapper does not
formalize all these law interfaces directly from a constructed iid/Poisson
probability space. The sources do include the exact exponential-to-uniform
cost transformation, the fixed-root iid finite moment bounds and the
physical star identities. Those are not asserted to mechanize every
model-to-interface identification.

The proof derives the actual regularized root estimate (Eq. (3)),
transport of deletion and regularization losses, signed local kernel
convergence, mixed determinant patterns, and the random-shape mixture.
None of these is assumed. This is **not** Eq. (4) or the final unrestricted
sampled-tree-ball conclusion. It makes no quenched claim.

## Prepared-cache replay

With Lean 4.24.0 and the pinned prepared Mathlib package cache:
`bash verify.sh /path/to/.lake/packages`. The default sibling providers are
`lean-wired-transfer-kernel` (immutable official commit
`f79f256bdcb2820af8f47fc4a15e95095d8dcc4d`, tree
`7e6fa3d4a0fd21cfd2b0d2d383ff0ac7efa2d4e1`) and
`lean-vanishing-root-resolvent` (official `0ddc108ab25086f6507067edc382fa4acf3f5397`,
tree `1dddbff454c3365f6ed7ebe2a030473ef2a2fd38`). Override these providers
with arguments 2 and 3 when replaying separately. Provider code is not
copied into this package. The wrapper checks hashes/pins, compiles into an
isolated temporary directory and checks the final standard-axiom line.
Author evidence is prepared-cache native checking of the complete
transitive source closure and the exact endpoint; a fresh whole-wrapper
run is separate.
