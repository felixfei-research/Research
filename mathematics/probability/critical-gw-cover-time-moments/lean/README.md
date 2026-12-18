# Fringe pruning: a Lean certificate

This supplement checks the deterministic sampling step for the fringe-pruning argument. It assumes a supplied retained-subtree walk of length at most 2L visiting the retained vertices, a pruning split (each deleted vertex descends from a first deleted child of height less than r), and L at most the cardinality of the designated tall-fringe set. Under these hypotheses, sampling the walk every r steps gives closed balls of radius 2r and proves the bound r N(2r) ≤ r + 2·|tall| for the minimum finite covering number.

This certificate does not construct the pruning data or the walk for arbitrary finite rooted trees. It does not verify the probabilistic or annealed cover-time results.

Run `bash verify.sh` with Lean 4.24.0. The script builds against the committed Mathlib lock and checks the three theorem audits.
