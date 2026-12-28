# Lean supplement: two-pin and row trace capacity in two-dimensional tagged ASEP

Companion to Felix Dongting Fei, *Diffusive invariance principle for the ordinary tagged particle in two-dimensional finite-range asymmetric exclusion*, specifically the pinned revised manuscript's Sections 4, 5 and 8. The existing [vertical conveyor geometry](../lean/README.md) package is unchanged. This separate supplement covers actual unrestricted trace and slice estimates for square-summable homogeneous complex coefficients on unordered finite subsets of the square lattice.

## Proven statements

- `ASEPTwoPin.actualComplexTwoPinL2`: for distinct sites a, b, the squared two-pin trace over n-point clouds is bounded by 12(n−1) times the full directed nearest-exchange energy. Relative to the manuscript's normalization this is 48(n−1) E_n(h). There is no assumption n≥2; the trace is zero in degrees 0 and 1.
- `ASEPTwoPin.actualPinSliceContr`: the fixed-pin annihilation slice C_z h(A) = h(A∪{z}) for z∉A, zero otherwise, belongs to the parent homogeneous square-summable chaos and E_n(C_z h) ≤ (1+192n) E_(n+1)(h). The finite number of incident bonds is controlled by the actual two-pin theorem.
- `ASEPTwoPin.actualRowTraceL2` and `ASEPTwoPin.rowTrace_eq_pins`: the sum of distinct second-site pin masses along one entire horizontal row (excluding the anchor itself) is bounded by 4(n−1) times the full directed energy, i.e. 16(n−1) E_n(h).
- `ASEPTwoPin.actualAffectedRowsTrace`: for any finite set D of row heights, the restriction to clouds containing an anchor and at least one *distinct* site in an affected row has squared norm at most 16 |D| (n−1) E_n(h). The proof includes the union bound when multiple particles or rows hit.

The energy defined by the formalization sums both directed orientations of every unit nearest-neighbor bond and all unordered n-clouds. The manuscript defines E_n by one half the sum over undirected bonds; hence the directed energy is exactly 4 E_n, by the definitions (the normalization translation is not a separate kernel theorem). This factor cancels in the slice ratio. The geometric proofs use explicit collision-free orthants and finite unit-flow Cauchy–Schwarz capacity in dimensions four and three. Across the entire row, orthants retain distinct horizontal second-site coordinates and their edge contributions are disjoint. Exact exchange involution and spectator n−1 multiplicity pass from pair marginals to unordered clouds. A positive norm soft cutoff has finite support on square-summable coefficients and does not increase exchange energy; finite-sum convergence gives the unrestricted inequalities directly.

This is **not a complete formalization of the functional CLT**, the low-momentum projections and weighted Fourier bounds, full sector estimates or Neumann extension, nor an arbitrary non-L² completed energy-space theorem. The existing publication remains unchanged. The theorem statements here explicitly use homogeneous square-summable complex coefficients; no probabilistic process or central-limit assertion is made.

## Verification and replay

17 project modules, 53 declaration axiom audits, all using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The actual native author replay used Lean 4.24.0, the pinned Mathlib revision in `lake-manifest.json`, independently copied read-only native stock, and an initially empty output directory for each frozen cohort. The exact source, audit, object and log fingerprints are recorded in `native-source-replay.json`. The original manuscript version and exact blob are pinned in `verification.json`. Binaries are not included. The stock source inventory is referenced by immutable Git blob and SHA-256 to the existing public Lu–Rowlett and Oseen–Frank packages, not copied or repinned.

From this directory in a clone of the repository:

```bash
python3 replay.py --preflight
```

This performs **source and metadata admission only**, not a portable dependency compilation. For a complete replay, prepare the exact pinned Lake package checkouts with built `.olean` and `.ilean` dependencies (see `lean-toolchain` and `lake-manifest.json`), then run `python3 replay.py --packages /path/to/built/pinned/packages --lean lean`. The runner verifies Git revisions and source fingerprints before isolated compilation; it neither builds nor updates shared caches. Optional `--cache-overlay` selects already trusted built stock. Full portable package-checkout replay has not been claimed here.
