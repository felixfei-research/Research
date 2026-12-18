# Lean certificate: the synchronized excursion window

Companion to Part I §4 of Felix Dongting Fei, *Accumulation, Boundary Dimension and Ranked Gaps in the Brownian Span Set* (17 December 2026).

Given the first-hit conditions, separation bounds, and two marked excursions used there, the certificate proves that no split at total time T+d reaches level c. It derives the normalized excursion interval from the start and duration bounds, derives the offset window for a hypothetical split, and combines these with the strict depth condition. In particular an attained maximum at that total time is strictly below c. The certificate treats the deterministic argument, not Brownian marking, the probability of synchronized windows, or accumulation of span gaps.

With Elan, run from this directory:

```sh
lake exe cache get
lake build BrownianWindows
lake env lean Verify.lean
```
