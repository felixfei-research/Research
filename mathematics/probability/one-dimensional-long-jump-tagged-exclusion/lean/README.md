# Lean certificate: first-chaos cancellation for tagged exclusion

Companion to §3, “First-chaos part,” in Felix Dongting Fei, *Invariance principles for a tagged particle in one-dimensional long-range asymmetric exclusion* (17 December 2026).

On every symmetric integer cutoff, the certificate simplifies the three displayed correction terms, reflects the sum to identify it with the truncated Qg(0), and proves zero total mass after inserting −Qg(0) at the origin. For 0 ≤ ρ ≤ 1, p ≥ 0 and |g| ≤ G, the finite absolute first moment is at most 3G times the cutoff first moment of p. This covers the finite algebra and reindexing, not the chaos derivation, Fourier estimates, or invariance principle.

With Elan, run from this directory:

```sh
lake exe cache get
lake build TaggedFirstChaos
lake env lean Verify.lean
```
