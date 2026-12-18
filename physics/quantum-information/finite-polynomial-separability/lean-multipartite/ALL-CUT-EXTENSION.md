# Three-qubit fixed-cut refinement

This extension formalizes the three-qubit case of the fixed-bipartition promise in Part II of the paper: no finite conjunction of weak polynomial inequalities characterizes full separability even on trace-one, positive-definite states that are strictly positive under every partial transpose and are separable across each fixed bipartition. On three qubits every nontrivial bipartition has a singleton side. The proof constructs the product projector mixtures across each such cut for the real X-state witnesses, without asserting full separability across all three parties.

This is a three-qubit refinement, not the strict-PPT embedding into larger dimensions or the open-ball result from Part III.

Run from the existing `lean-multipartite` project, with its unchanged dependency lock:

```sh
lake build
lake env lean -o .lake/build/lib/lean/ThreeQubitAllCut24.olean ThreeQubitAllCut24.lean
lake env lean ThreeQubitAllCutAudit.lean
```
