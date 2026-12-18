# Compact-cell clock in dimensions at least three

This supplement formalizes the higher-dimensional branch of “The compact-cell clock calculation” in [Unscaled cell limits and exact clock constants for high-level Sierpiński gaskets](https://github.com/felixfei-research/Research/blob/a0766733ed7a882f7c3c05a002654e601c798ec0/mathematics/probability/chk-unscaled-gasket-cell-limit-clock/proof.tex). It derives positivity and finiteness of the cone capacity c_d, convergence of the resistance factor to (d+1)/c_d, and the exact time-scale equivalent with coefficient d! c_d/[2(d+1)] multiplying l^(2−d).

The proof defines unit edges using regular-simplex coordinates, uses half the oriented edge sum to obtain the unordered-edge energy, and proves equality of the grounded first-level finite-cell and cone capacities when the radius collar is contained in the cell. It derives the finite charge formula, identifies the weighted cap via harmonic minimization, computes the corner delta energy, and obtains port charge convergence to 2. Monotone capacity convergence and the exact shifted binomial term give the resistance and time limits.

Inputs are the first-level and corner trace normalization, the finite cap and corner harmonic data, the off-port equilibration bound for the corner function, and the bounded resistance order in dimension d ≥ 3 from Croydon–Hambly–Kumagai and the manuscript's cited compact-cell facts. The clock is defined using the exact finite network formula in their Remark 3.3. The supplement does not prove the gasket heat-kernel or equilibration theorems, the dimension-two clock, the stochastic cell-process limit, or convergence of projected paths.

## Verify

Use Lean 4.24.0 and the Mathlib dependency revisions in `lake-manifest.json`.

```sh
bash verify.sh /path/to/.lake/packages
```

The verifier checks source hashes, compiles in a fresh directory, and prints the three statement and axiom audits.
