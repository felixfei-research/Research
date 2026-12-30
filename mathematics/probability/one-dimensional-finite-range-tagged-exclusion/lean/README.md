# Native full theorem: ordinary tagged particle in one-dimensional finite-range asymmetric exclusion

This source package specializes the actual marked exclusion process to a finite horizontal carrier. It targets the full path invariance principle, the scaled covariance of the ordinary physically marked particle at arbitrary real times, and the positive variance bound of the original paper. The main theorem is `ASEP1D.ordinaryTaggedPaperMainTheorem`. The original rate support is not assumed symmetric: a signed carrier with zero extension gives the identical jump rates, and `ASEP1D.paperSymmetricGeneration` proves the generating condition agrees with the paper. The Brownian law is represented horizontally; `ASEP1D.horizontalJ1RawDistance` gives the scalar compact J1 time-change distance. The stronger compatible fixed-integer-horizon probability law yields arbitrary finite-horizon J1 weak convergence at the continuous Brownian limit.

Pinned Lean 4.24.0 and Mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7. Exact source and binary fingerprints and standard-axiom audits are in replay-admission.json; source-order.txt gives project dependency order. The 2343 previously audited two-dimensional/analytic-provider modules must be verified and bound to their exact separately archived source/artifacts; they are not additional new 1D modules. No binaries are included here. The full original paper stated main theorem passed final independent cold audit. The final independent replay verified an exact signed prefix and provider extension, then freshly compiled 17 new 1D modules. The source package includes the precise scope and verification counts; it does not claim that all modules were recompiled in one new run.

Local preflight (source identity and actual predecessor graph only):
```sh
python3 replay.py --provider-root ../../axis-biased-tagged-exclusion/lean-two-pin-row-trace --preflight
```
Use the correct provider source path relative to the checkout. The full native replay additionally takes `--stock PATH --lean PATH` for the **exact** pinned official artifact union and Lean commit; it compiles the entire provider closure then the 1D modules into a fresh object directory. This native stock binary fingerprint is platform-specific, so other platforms must separately recreate and admit a pinned source-aware stock build rather than pretend this specific binary hash applies. No cross-platform full build has been claimed. The parent 2D project contains the source-aware stock admission recipe.

## Proof statements and verification

- [Complete original theorem](ASEP1DOrdinaryTaggedPaperFinal.lean)
- [Scalar J1 and generating support bridge](ASEP1DPaperStatementBridge.lean)
- [Brownian law](ASEP1DHorizontalBrownianLaw.lean)
- [Exact original finite-rank flux kernel source](TaggedFiniteRangeRankFlux.lean)
- [Full verification](verification.json), [native independent summary](independent-verification.json), [source and provider admission](replay-admission.json), and [prior finite-rank-only verification](rank-flux-core-verification.json).

The original manuscript [LaTeX](../one-dimensional-finite-range-tagged-exclusion.tex) is unchanged.
