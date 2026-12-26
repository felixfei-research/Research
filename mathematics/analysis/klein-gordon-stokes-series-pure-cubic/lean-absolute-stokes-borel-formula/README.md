# Absolutely convergent Stokes-series formula for Klein–Gordon Borel sums

This source-only supplement extends [the actual infinite lateral jump](../lean-actual-infinite-lateral-jump/README.md) for the [paper](../klein-gordon-stokes-series-pure-cubic.pdf). Prior packages and manuscript are unchanged.

For the normalized analytic odd coefficient envelope, holomorphic uniqueness identifies the original full source with its Taylor coefficients on the first disk, including exact reflection in the Fourier index and parity in the Borel argument. At the common first-resonance endpoint μ=√8, the ±3 projection is exactly the third sine mode, with sine coefficient 2i times the positive third Fourier coordinate.

The actual source derivative is bounded logarithmically near both poles. Jordan's sine inequality yields a square-integrable angular majorant (inverse quarter-power control). Finite-circle Parseval and a uniform Bessel estimate imply the weighted derivative coefficient square sum is finite at μ. Consequently every individual original full-source Fourier-coordinate Taylor series converges absolutely at μ; Abel's theorem identifies its sum with the actual common source endpoint.

The formal inverse-coordinate conversion r=iz, full forcing F₃=−N(φ), sine factor and Borel factorial give the term-by-term formula of the originally normalized Stokes series. The main theorem proves absolute summability of that series and identifies its scalar sum times sin(3τ) with the Wiener-norm limit of exp(rμ) times the true infinite lateral Borel-Laplace difference, upper minus lower, as real r tends to positive infinity. This proves the formula for the canonical Borel sums; the external named GGSZ stable/unstable physical inner-solution identification, nonvanishing and the breather result remain outside the checked scope.

## Replay

135 modules: 13 new and 122 byte-identical shared references. 235 distinct explicit audits, 22 new. Use Python 3, Git, Lean 4.24.0 and pinned Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7:

```sh
lake exe cache get
python3 replay.py
```

The runner checks source order and fingerprints, package revisions, pinned sources and 137 toolchain modules. It creates fresh project objects in an isolated temporary workspace. Sixteen identified dependency modules are rebuilt from exact pinned source; missing cache objects can also be rebuilt. Default per-process memory limit: 6144 MB.

[SHA256SUMS](SHA256SUMS) pins inputs; [audited-declarations.tsv](audited-declarations.tsv) records all 235 explicit audits with only standard Lean axioms. [verification.json](verification.json) records scope and replay counts.
