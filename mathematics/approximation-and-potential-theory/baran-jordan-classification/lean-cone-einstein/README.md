# The solid-cone metric is not Einstein

This Lean supplement verifies the explicit solid-cone negative answer in §§4–5 of the [Piazzon counterexamples](../piazzon-counterexamples.md), in every dimension `d=k+1` with `k≥2`. Starting from the actual ellipse metric of the [cone metric supplement](../lean-cone-ellipse-metric/), it proves the warped coordinate pullback, computes the inverse metric, and derives the Levi-Civita coefficients directly from metric derivatives. The Ricci tensor is constructed from those coefficients and differentiated in the open chart. At each symmetry-axis point its radial unit value is `k/4` and the coordinate tangential value is `fk/4 + 3(k−1)/4`, where `f=sin²(t/2)` is the angular metric coefficient. Thus no scalar multiple of the metric equals the Ricci tensor even at such a point.

The correspondence between the inscribed-ellipse metric and the Baran metric is the cited BLMR Theorem 4.1 in the manuscript. This supplement does not reprove that result or the general Jordan classification.

Use official Lean 4.24.0 and the prepared dependencies at the revisions pinned by the sibling cone metric supplement. The verifier checks the exact prerequisite source files and lock, then builds only in a disposable directory and audits all three theorem signatures.

```bash
LEAN_PACKAGES=/path/to/.lake/packages LEAN_BIN=/path/to/lean bash verify.sh
```
