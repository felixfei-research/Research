# One fixed annular discipline and failure of the heavy-traffic limit

This Lean supplement follows the main theorem in [Failure of the
heavy-traffic process limit for a fixed symmetric queue](../proof.tex).
It fixes one PS/LCFS positional table for all traffic scales
and proves nonconvergence under the physical window representations and
the local-(J_1) implication in the theorem statement.

The formal proof verifies (r_n=n/n^{1/\alpha}), the eventual
admissibility of the prescribed arrival rates, and the strict interval
for the separating Hölder exponent. It lifts hit-conditioned
processor-sharing roughness to positive excursion mass, finds a single
window length and positive band, derives the rooted (PS) and (LCFS)
occupation-law distinction, and constructs a bounded continuous
separator. It uses the excursion-block strong laws to derive the reward
ratio by clock inversion and dominated convergence. The pure stationary
expectations are then obtained by finite-window convergence and a
uniform late reset, not supplied as distinct limits. The mixed replay
uses the same stationary residual state and future marks. On the two
annular subsequences the fixed table realizes the two pure limits, and
the reset yields a contradiction with convergence from the empty state.

Named inputs from the manuscript are the pure-process functional limits,
hit-conditioned roughness and (LCFS) interior regularity, the physical
marked window/coupling and clearing representations, the independent
Poisson excursion-block strong laws with their means, and the measurable
path-space interfaces. The final continuous-limit (J_1) implication
(for paths with vanishing jumps) is an explicit input; the Lean source
does not implement the Skorokhod topology, construct the queue process
or reprove the two pure (J_1) theorems. The conclusion is not
non-tightness.

Reproduce with `./verify.sh /path/to/prepared/.lake/packages` using Lean
4.24.0 and the pinned Mathlib cache. The default provider directory is
the parent manuscript directory; for a detached package, pass that
directory as the second argument. The verifier checks the existing
[finite annular replay source](../lean/ZwartAnnular.lean) and the new
source hashes, rebuilds in a fresh directory, and prints the statements
and axiom dependencies.
