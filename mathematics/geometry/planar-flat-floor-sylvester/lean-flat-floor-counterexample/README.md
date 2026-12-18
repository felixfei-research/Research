# The flat-floor Sylvester counterexample

This supplement verifies the counterexample in Part II of [the paper](https://github.com/felixfei-research/Research/blob/a913ab57db1a1fc167eabfc3b1939c1e83059d9e/mathematics/geometry/planar-flat-floor-sylvester/proof.md#part-ii-a-five-vertex-counterexample-to-the-printed-flat-floor-upper-bound). The normalized pentagon, represented by its explicit supporting half-spaces, is compact and convex, has area one, and meets its supporting line exactly in the required unit floor. For three independent uniform draws, a measurable subset of the event that all three points lie on the boundary of the convex hull with that floor has probability strictly greater than the square value `5/36`.

The proof uses 6,257 verified eight-grid triples of cells and all six label permutations. The exact integer tests certify every corner choice, and separate affine interpolation transfers them to every sample in each box. The disjoint measurable boxes are contained in the actual hull-boundary event; the product volume gives the strict comparison. This verifies the strict counterexample, not the stronger numerical estimate in the manuscript or the lower bound in Part I.

## Replay

With the pinned Lean toolchain and Mathlib cache, run:

```sh
lake exe cache get
bash verify.sh
```

The script checks the source hashes and rebuilds sequentially for bounded memory. The final file prints the exact main-theorem axiom audits.
