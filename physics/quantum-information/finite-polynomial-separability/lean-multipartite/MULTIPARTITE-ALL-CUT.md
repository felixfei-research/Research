# Multipartite fixed-cut refinement

For a finite family with at least three nontrivial factors, no finite conjunction of weak polynomial inequalities characterizes full separability on the trace-one, positive-definite states that are strictly positive under all partial transposes and separable for every fixed bipartition (Part II). The proof uses the three-qubit fixed-cut result and transfers it with a trace-normalized local embedding, a diagonal product complement, and pullback of matrix-entry polynomials. It treats arbitrary finite factors and arbitrary labeling; it does not establish Part III's open-ball refinement.

The existing `lean-multipartite` lock and base sources are unchanged. With the three-qubit fixed-cut extension also present, run:

```sh
lake build
lake env lean -o .lake/build/lib/lean/MultipartiteDensity24.olean MultipartiteDensity24.lean
lake env lean -o .lake/build/lib/lean/ThreeQubitAllCut24.olean ThreeQubitAllCut24.lean
lake env lean -o .lake/build/lib/lean/MultipartiteAllCut24.olean MultipartiteAllCut24.lean
lake env lean MultipartiteAllCutAudit.lean
```
