# Two zero-mean stack diagnostics

The theorem `WannierStackDiagnostics.section82_two_stack_diagnostic` formalizes the two explicit examples in §8.2 of [the manuscript](../proof.md). Both sequences have uniformly vanishing interval means. The powers-of-two stack has unbounded height but constant height on each interval that avoids its zero-density set of jumps. For the bilateral substitution stack, every translated block at a suitable scale must meet any deletion set that bounds the remaining interval oscillations. This prevents uniform-zero-density deletion.

The code uses the unchanged [finite substitution module](../lean/WannierTiles.lean). It proves the vanishing means by a fixed-scale argument, without the manuscript's particular square-root discrepancy constant. It does not formalize a Wannier operator, Chern obstruction, or a classification of general stacks.

Run `./verify.sh /path/to/.lake/packages` with the pinned Lean version and prepared Mathlib packages. The runner rebuilds both source modules in a fresh directory and prints statement and axiom checks.
