# Lean certificate: the finite signed block merge

Companion to “Block construction and all volumes” in Felix Dongting Fei, *Long-range Gaussian Nishimori coexistence* (17 December 2026).

For a signed complete graph whose good–good observations are correct, if the good vertices outnumber twice the bad vertices, every maximum-satisfaction labeling agrees with the truth on the entire good set up to one sign. The code models signs as Boolean parity, flips the minority, and sums an edge-by-edge gain bound. The ordered objective counts both directions and has label-independent diagonal terms; for symmetric observations it has the same maximizers as the unordered objective. The certificate covers the deterministic merge, not Gaussian error probabilities or coexistence.

With Elan, run from this directory:

```sh
lake exe cache get
lake build NishimoriMerge
lake env lean Verify.lean
```
