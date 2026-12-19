# Joint law of the largest tangential coordinate and its normal mark

This Lean development checks the joint distribution conclusion in Theorem 1
of the [manuscript](../proof.md). For the normalized finite conditioned complex
Ginibre density, at every wall position a ≥ √2, it proves convergence
of the joint cumulative probability at height t ∈ ℝ and normal mark q ≥ 0
to F₂(t)(1 − exp(−2aq)). The scaled coordinates are √2 N^(2/3)(Im z − √2)
and N(Re z − a). A finite height tie is resolved by taking the least normal
coordinate among the tied points. The result includes the critical wall.

The limiting reference is formed by marking the distinct classical unmarked
Airy heights independently, using a product of normalized rate-2a exponential
measures. Compact occupancy is transferred by void laws, then finite height
bins locate the highest mark. Proved strip tightness and the scalar
largest-coordinate law remove the compact restrictions. The explicit
external interfaces supply classical unmarked Hermite/Airy kernel and strip
inputs, unmarked Airy finite-strip generating laws and distinctness, and the
classical unmarked Airy maximum CDF. They do not supply a marked convergence
law, mark independence, or the joint conclusion. This checks the joint CDF,
not a general weak point-process convergence theorem.

Main theorem: `GinibreWall.edgeActual_ginibre_joint_max_mark`.

## Replay

Use Lean 4.24.0, commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`,
and the nine prepared compiled dependencies from the neighboring
`lean-exact-wall-probability/lake-manifest.json`, including Mathlib
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Set `DEPENDENCY_ROOT` to their
packages directory if it is not at the default path. Run
`sh verify-joint-max-mark.sh` here. The verifier checks source hashes and
compiles into disposable scratch without changing any provider. The preceding
scalar package is pinned at public commit
`f0657509db04b00d0374c2af9c4bdb34666e8c79`.
