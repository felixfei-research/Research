# Finite transfer-current deletion bound

Companion to Eq. (2), “Transfer current and a deletion bound,” in the Makowiec critical-disorder spanning-tree manuscript (proof.tex blob 0730bfbd3194bf9117b1aad82163738115dbeea3).

For real shifted symmetric nonnegative bilinear forms and supplied exact retained and full linear solves, the code constructs the removed form from a finite family of rank-one columns and proves both sides of the deletion inequality by completing squares. In a finite network the supplied linear functionals are the pairings with the edge columns, so this gives the stated finite bound when the solves are the corresponding shifted resolvent actions. No existence or uniqueness of inverses, infinite-network form-domain extension, transfer-current tree law, PWIT limit, or convergence theorem is formalized.

Replay with `bash verify.sh`.
