# Effective dipole doublets: uniform operator norm and quantum gap

This is the finite effective-model result in [Section “Effective dipole doublets” of the signed transverse-field Ising manuscript](https://github.com/felixfei-research/Research/blob/6c33c4e75b5d9082c5b6b017cc29bfeb79809152/physics/mathematical-physics/signed-tfim-spectral-width-quantum-gap/proof.tex#L90).

For arbitrary finite centers in R³ separated by R>0 and moments of length at most d, the proof constructs the zero-diagonal interaction matrix with its exact off-diagonal bilinear Coulomb-Hessian entries. Separation permits disjoint ball smearing. The regularized quadratic estimate, off-diagonal limit and exact double-ball Hessian identity give uniform spectral width and Hilbert-space operator norm bounds of order d²/R³. Applying the pinned signed TFIM lower-gap theorem gives a size- and geometry-independent positive gap above the stated explicit sufficient field threshold, for either fixed common overall dipolar sign. This is a theorem for the effective doublet model, not a microscopic electronic-material model.

The principal statements are `SignedTFIM.physicalDipole_bounds_R_cubed`, `SignedTFIM.effectiveDipole_operator_norm_R_cubed` and `SignedTFIM.effectiveDipole_signed_highField_gap`; the source contains their transitive axiom audits.

## Offline replay

Use the public repository at commit `6c33c4e75b5d9082c5b6b017cc29bfeb79809152`. First build or obtain independently verified oleans of its `physics/mathematical-physics/signed-tfim-spectral-width-quantum-gap/lean` project at that exact commit using the original `SignedTFIMReplay` Lake target and the official locked dependencies. Keep this existing build intact. For a standard Lake checkout:

```sh
base=/absolute/path/to/public-checkout
export TFIM_BASE_PROJECT="$base/physics/mathematical-physics/signed-tfim-spectral-width-quantum-gap/lean"
export TFIM_CACHE_PROJECT="$TFIM_BASE_PROJECT"
bash verify.sh "$base"
```

For a separated verified build or dependency cache, set those project variables to the corresponding directories. The baseline project must contain its unchanged pinned tracked source files and `.lake/build/lib/lean/TFIMFullGap.olean`. The dependency project must have the exact locked Git checkouts and their complete prebuilt oleans under `.lake/packages`. The script checks the baseline source bytes and compiler commit, verifies every dependency revision against the original manifest, and assembles the search path itself. It runs all fourteen add-on modules serially in a disposable directory and checks the main axiom audits. No dependency is downloaded, installed, rebuilt, or written by this script. The prior verification of the baseline build remains a prerequisite; a source comparison alone does not authenticate prebuilt oleans.

Optionally, `bash verify.sh "$base" --prepare-lake` prepares a clean separate Lake source overlay, with all fourteen add-on roots registered and the original target and dependency lock preserved. This command does not build the overlay or fetch any dependency. It prints the new directory, which can be removed after inspection.
