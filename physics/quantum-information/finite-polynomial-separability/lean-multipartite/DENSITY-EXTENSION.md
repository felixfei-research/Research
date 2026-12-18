# Multipartite density-matrix obstruction

This extension proves that full separability on positive-semidefinite trace-one matrices cannot be characterized by one finite conjunction of weak real polynomial inequalities, without auxiliary variables, when at least three finite local factors are nontrivial and all factors are nonempty. The two named statements cover three distinguished factors with ancillary factors and arbitrary finite party labels. This does not address the enlarged strict-PPT, fixed-cut or open-set refinements.

In a clean copy of `lean-multipartite/`, keep the existing sources and lock unchanged. Use Lean 4.24.0 and the verified cache for the Mathlib revision in `lake-manifest.json`. From that directory run:

```sh
lake build
lake env lean -o .lake/build/lib/lean/MultipartiteDensity24.olean MultipartiteDensity24.lean
lake env lean MultipartiteDensityAudit.lean
```
