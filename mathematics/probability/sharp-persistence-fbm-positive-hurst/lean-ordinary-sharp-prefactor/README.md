# Lean supplement: sharp persistence above Hurst index one half

This source supplement formalizes the continuous closed unit-wall persistence equivalent in [Sharp persistence for fractional Brownian motion with Hurst index above one half](https://github.com/felixfei-research/Research/tree/b247aa7ebe8f7b2cd2966a7cc91b04eb9d9b523f/mathematics/probability/sharp-persistence-fbm-positive-hurst), by Felix Dongting Fei. For each fixed 1/2 < H < 1, the survival probability on [0,T] multiplied by T^(1−H) converges to a positive finite constant. The theorem uses a standardized continuous Gaussian reference process and the classical logarithmic persistence exponent of [Molchan (1999)](https://doi.org/10.1007/s002200050669) in the closed-wall convention.

The main declaration is `PositiveHurstFBM.continuousOrdinaryFBM_unitWall_sharp_of_molchan` in [FBMOriginalSharpPrefactor.lean](src/FBMOriginalSharpPrefactor.lean). The supplement does not formalize the fixed-H power remainder, the equivalent small-wall formulation, or strict-to-closed-wall comparison. It does not address H ≤ 1/2 or integrated fBM.

## Replay

Use Python 3.9 or later, Git and Lean 4.24.0 (compiler commit beginning `797c613e`). Prepare a built Mathlib dependency tree at the exact revisions in [DEPENDENCIES.tsv](DEPENDENCIES.tsv), as for a Lake checkout of Mathlib at its listed revision. Provide the absolute path to the Lean 4.24.0 compiler executable (not a launcher) the Mathlib dependency directory containing the listed package checkouts, and an existing writable scratch parent outside the source checkout and all dependency checkouts (for example `/tmp` on a typical Unix installation):

```sh
python3 verify.py /path/to/lean /path/to/project/.lake/packages /tmp
```

Before replay, check the full source/support manifest with `sha256sum -c SHA256SUMS` (or `shasum -a 256 -c SHA256SUMS` on macOS). The verifier checks all 86 packaged Lean source files and checks the roots and HEAD commits of the external dependency checkouts. It accepts only ordinary trusted checkouts and trusted prebuilt Lean/Mathlib libraries supplied by the caller. The root and revision checks do not verify tracked working-tree contents, Git configuration, built object bytes, or compiler and library binary provenance; external libraries are not rebuilt. It builds 85 science modules and a separate axiom diagnostic from source in fresh temporary storage. It does not reuse any prebuilt project objects. The diagnostic checks the main statement and reports the three axiom sets, restricted to `propext`, `Classical.choice` and `Quot.sound`. The verifier neither installs dependencies nor writes into the dependency checkouts.
