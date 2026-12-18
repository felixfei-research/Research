# No imaginary-axis zero of the observed finite Markov resolvent

This formalizes the exact obstruction in §7.4 of *Mori–Zwanzig reduction beyond an orthogonal generator*. For every finite irreducible continuous-time Markov chain with positive stationary weights, the imaginary-axis shifted generator is bijective on centered complex observables. For every nonzero centered resolved input, pairing the resolvent solution with that very input has strictly positive real part. In particular the compressed resolvent has no nonzero kernel on any centered resolved subspace, including the centered observables of every deterministic readout. Detailed balance is not assumed.

The proof uses the actual jump-rate generator, the stationary balance identity, the weighted Dirichlet form, and irreducible paths. It neither proves the positive approximation theorem of §7.1 nor the general analytic and Hamiltonian results of the paper.

From this directory run `lake build` and `lake env lean Verify.lean`. Lean and all Mathlib dependencies are pinned.
