# The affine-measurement Fisher maximum of a convex body

This Lean supplement verifies the first assertion of the theorem in §§1–2 of [Classification of Convex Baran Bodies by Euclidean Jordan Algebras](../classification.md), by Felix Dongting Fei: the supremum in (1) is the squared Baran norm and is attained for every interior point and direction. It uses all finite measurements by nonzero ordinary affine maps that are nonnegative on the body and sum to one there. The derivative in each Fisher summand is the linear part of that same affine map, and the denominator is its value at the given interior point.

The proof derives compactness of the normalized dual set, the half-space and ellipse equivalences, and the positive finite contact combination producing an exact maximizing measurement. It takes the classical inscribed-ellipse characterization by Burns–Levenberg–Ma'u–Révész, Theorem 4.1, as the named input in the exact angular form (3), together with the nonnegative homogeneity of the norm. It does not reprove that pluripotential identification or the reverse Jordan classification.

Use official Lean 4.24.0 and prepared dependency builds at the revisions in `DEPENDENCIES.txt`. The verifier checks clean pinned sources and exact package bytes, builds in disposable output, and audits both theorem statements.

```bash
LEAN_BIN=/path/to/lean bash verify.sh /path/to/.lake/packages
```
