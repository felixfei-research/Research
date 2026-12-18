# Lean certificate for the six-site repulsive spectator construction

`ProtonSites.concrete_spectator_gap` proves $2F_3-F_2-F_4>0$ for the paper's six planar sites and exact spectator weights, taking the in-plane direction to be $(1,0)$. Each $F_k$ is the finite minimum over all size-$k$ subsets (15, 20, and 15 entries respectively), using actual Euclidean reciprocal distances and shifts over the reals. The certificate covers the finite construction, not the continuum 18-proton energy or binding theorem.

With [Elan](https://github.com/leanprover/elan) installed, in this directory run:

```sh
lake exe cache get
lake build ProtonSites
lake env lean ProtonSites.lean
```

The proof uses only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Lean 4.24.0 and the entire Mathlib dependency graph are pinned. The unchanged proof has already passed a kernel replay under this Lean/Mathlib pin.

Paper: Felix Dongting Fei, *Molecular Coulomb energy need not be convex for eighteen fixed protons*, 17 December 2026, “Discrete instance and repulsive shifts.”
