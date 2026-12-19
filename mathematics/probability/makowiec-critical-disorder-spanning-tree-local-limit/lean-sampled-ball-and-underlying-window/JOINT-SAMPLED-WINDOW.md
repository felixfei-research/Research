# Joint unrestricted sampled ball and fixed underlying marked window

The printed theorem in
[the original manuscript](https://github.com/felixfei-research/Research/blob/800f5b6638471e431bd55831a9bf7b251591b840/mathematics/probability/makowiec-critical-disorder-spanning-tree-local-limit/proof.tex)
(source blob `0730bfbd3194bf9117b1aad82163738115dbeea3`) includes a joint
observation. This package treats both outputs in one test: the actual
unrestricted labelled sampled ball at every fixed radius, and the
underlying rooted exploration at every fixed finite real cost cutoff
and hop radius with the true tree/forest indicators. The Lean endpoint
is `MakWindow.actual_joint_sampled_ball_from_eq3`.
Tests are bounded and continuous in the actual label coordinates at
each fixed pair of shapes and fixed smaller-window mark pattern.
The charts fix the common root; charts invariant under relabelling
in particular apply to the ordinary rooted unlabelled naming of vertices.

The smaller-window marks are read from the *same* sampled tree or wired
forest as the unrestricted ball. They are not averaged or resampled.
The proof of the actual two-finite-window law
`actual_joint_nested_label_mark_windows` uses simultaneous unmarked
chart stabilization and one set of conditional transfer probabilities
on the larger chart. The nested finite patch inclusion, slot identity
and label restriction are checked. The passage to the unrestricted
sampled graph controls both observations in one test, keeping the
smaller fixed window unchanged on the bad-event complement. The main
composes the previously checked Eq. (3), conductance tail to Eq. (4),
and finite-window interfaces with explicit primitive measurability,
marked mass transport and unmarked doubled-ball tightness. It does
not construct the classical iid/PWIT coupling or DPP law from raw
probability spaces. No quenched or stronger topology claim.

## Prepared-cache replay

Run `bash verify-joint-sampled.sh /path/to/.lake/packages` using the
pinned Lean 4.24.0 / Mathlib cache. It compiles only into isolated
scratch and checks all three named standard-only audits. Its four
source-provider paths can be overridden by arguments 2–5. Default
siblings are the finite-window, wired-transfer, vanishing-resolvent,
and unrestricted-sampled-ball packages. Their existing Lean sources
are not duplicated and their exact manifests are checked. Native
author evidence checks the exact 3-headline audit and all own
transitive source modules; a fresh whole-wrapper run is separate.
