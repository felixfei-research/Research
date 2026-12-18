# Supercritical Ginibre wall: the whole upper edge strip

This supplement formalizes the whole-strip Laplace limit in [Section 4](../proof.md) of *Free Energy and Marked Microscopic Limits at a Fully Collapsed Ginibre Wall* (Felix Dongting Fei). It uses the original normalized finite wall law with \(u=N(\Re z-a)\) and \(v=N^{2/3}(\Im z-\sqrt2)\), every fixed \(a>\sqrt2\), and strips \(u\ge 0, v\ge s\) for arbitrary real \(s\).

The classical inputs are the unmarked scaled GUE/Hermite projection and compact kernel limits, together with the finite and tight unmarked diagonal traces on upper intervals. They are explicit hypotheses. The supplement proves the exponential normal-coordinate envelope for the actual conditioned diagonal, the finite first-moment identity, and the actual probability bound for escape from large rectangles. It then identifies the whole-strip Laplace limit as the limit of the previously formalized marked Fredholm functionals on growing rectangles.

The principal results are `GinibreWall.edge_strip_actual_noescape` and `GinibreWall.edge_actual_ginibre_marked_Airy_strip_Laplace`. The second statement is about common limits of Laplace functionals; it does not use a single Fredholm series written over the unbounded strip. The critical case, a separate weak point-process topology, and the Tracy–Widom maximum are outside this supplement.

## Replay

Run `./verify-strip-laplace.sh` with Lean 4.24.0 and trusted prepared artifacts for the nine incumbent locked dependencies. The script checks the exact toolchain, lock and source hashes, rebuilds the required source closure in a disposable directory, and verifies the stated axioms. It does not download or modify the dependency preparation. Paths can be set with `GINIBRE_PAPER_ROOT`, `GINIBRE_BULK_ROOT`, `GINIBRE_AIRY_ROOT`, and `DEPENDENCY_ROOT`.
