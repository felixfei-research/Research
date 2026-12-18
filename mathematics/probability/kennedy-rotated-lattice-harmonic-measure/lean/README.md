# Lean verification: finite Kennedy direction corrections

Supplement to [the Kennedy rotated-lattice harmonic-measure manuscript](https://github.com/felixfei-research/Research/tree/7e13793a282830b348b9e234532011925b40e403/mathematics/probability/kennedy-rotated-lattice-harmonic-measure), section “Bulk correction and entry into a thin layer.”

The source checks exact first-order conditional drift cancellation in any linear projection of the finite square, triangular, and honeycomb direction sets. The ordinary model uses all directions with uniform weights and no correction. The nonbacktracking model removes the incoming step's reverse and uses the correction \(v/(q-2)\); the corresponding uniform mean corrected increment is zero. The square and triangular reverse tables and the sign reversal across the two alternating honeycomb colors are checked explicitly. This finite algebra does not formalize the random walk as a stochastic process, a variance lower bound, the martingale limit, the boundary renewal argument, or continuum harmonic measure.

Source SHA-256: `a199b4dedc9521175c2c94ffd0c8dd7e590a472a089084bd454ae08001548b49`. The six source-level statement/axiom checks use Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`; the axiom lists contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Replay

```sh
lake exe cache get  # optional Mathlib cache download
lake build
lake env lean KennedyFinite.lean
```
