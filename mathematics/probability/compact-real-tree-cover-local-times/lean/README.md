# Lean certificate: comparison for a common graft driver

Companion to “A common driver for grafts” in Felix Dongting Fei, *Compact real tree cover times and local times*.

For two continuous positive solutions of the common-driver integral equations, their separation on any jointly positive initial interval is at least the initial separation. The certificate excludes the first hit of half the initial separation using interval integral monotonicity. It also derives that if the upper solution reaches zero, the lower one has a zero strictly earlier. Given the strict-ancestor and absorbing descendant-neighborhood conditions, at most one positive starting value can have a zero but no zero neighborhood. These are deterministic statements; the certificate does not construct the real-tree, Bessel, or Ray–Knight fields or prove the cover-time theorem.

With Elan, run from this directory:

```sh
lake exe cache get
lake build GraftSeparation
lake env lean Verify.lean
```
