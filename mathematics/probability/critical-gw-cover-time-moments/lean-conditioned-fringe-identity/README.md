# Conditioned Galton–Watson fringe-count identity

This verifies the exact conditioned fringe-count calculation in “Cover-Time
Moments of Critical Galton–Watson Trees with Finite Variance”, manuscript
proof blob `7bdedcb99b33c9cab84b1731469b94d889df249b`, section “Fringe
pruning”. It is separate from the existing deterministic fringe-cover
certificate. The law is specified by any normalized countable offspring
probability mass function on the nonnegative integers. The conditioned
size is a positive N with P(S_N = N−1) > 0. No criticality, moment, or
extinction assumption is needed for this finite identity.

Trees are encoded by their finite preorder offspring words, not by an
external recursive tree datatype. The decoder starts at one open root slot,
and at each vertex assigns the recorded number of new ordered offspring
slots, always consuming the leftmost slot. The checked code/event equivalence
is that this decoder first exhausts its slots exactly at N. At each vertex
the unique nonwrapping first-descent block exhausts that vertex's new slots
before touching any of the other waiting slots.

For arbitrary nonnegative rewards on fringe words, the expectation of the
total reward under the exactly normalized size-N law is N times the sum
over m = 1,…,N of the unconditioned size-m reward mass multiplied by
P(S_(N−m) = N−m), divided by P(S_N = N−1). Both factorization and the
unique good cyclic start are proved, not hypotheses. Conditioning uses
countable product weights, allowing infinite nonnegative expectations.
The proof does not formalize a continuum random tree, local central limit
theorem, entropy bound, or convergence of cover-time moments.

Use Lean 4.24.0 (compiler commit
`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`) and the prepared exact official
dependencies specified by `lake-manifest.json`, including Mathlib
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. To compile and audit with fresh
scoped outputs and read-only dependencies, run
`LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/.lake/packages`.
Author evidence: cumulative native builds of all fourteen proof modules and
a separate audit of six endpoints; the full fresh wrapper was not rerun.
