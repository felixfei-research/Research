# The localized pure fermionic reservoir in Lean

A formalization of the whole-space density, norm, support radius, and kinetic bounds
for the pure localized correction in §2 of Felix Dongting Fei's
[*Strong lifting of spinless fermionic densities and continuity of the Levy–Lieb and Lieb functionals*](https://github.com/felixfei-research/Research/blob/fc7df03b4d5104bf6a3dd2705b7cdde6e4bf197f/physics/mathematical-physics/spinless-fermionic-density-lifting/spinless-fermionic-density-lifting.tex#L134-L158).

**Theorem.** For any positive spatial dimension and particle number, any scale
δ > 0 and nonnegative density root a of finite mass with square-integrable weak Cartesian
derivatives, the construction gives a single real spinless antisymmetric wavefunction on
whole-space configurations. It has one-body density a² almost everywhere, squared norm
∫a²/N, and vanishes pointwise where the square root of the sum of squared pair distances
exceeds δ/2. Its actual weak particle-coordinate derivatives are square-integrable and
their total energy is bounded by C(d,N)(∫|∇a|² + δ⁻²∫a²). The theorem gives the
explicit signed lattice Slater state; the weak derivatives are constructed, not assumed.

The exact entry is
`FermionicReservoir.literal_localized_pure_spinless_reservoir` in
[`FermionicReservoir/LocalizedPureReservoir.lean`](FermionicReservoir/LocalizedPureReservoir.lean).
The chart represents spatial dimension and particle number as successors; the theorem
takes explicit square-integrable weak-derivative witnesses for the input. Its scope
covers the paper's N ≥ 2 range (the Lean statement also permits N = 1). It uses a
cosine-square grid and global weak tests rather than the paper's local gluing proof.
The lemma's separate exterior-zero assertion for densities supported in Ω, its
bounded-domain Dirichlet extension, §3 nodal estimates and strong density lifting,
and §4 constrained-search continuity are not formalized by this package. No
spinful or potential-representability statement is made.

## Reproduce the statement and axiom check

Requires Git, Python 3 and Lean/Lake **4.24.0** (selected by `lean-toolchain`).
The sole direct dependency is public Mathlib revision
[`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7),
including its pinned dependency manifest. Run from the package root:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
python3 replication/hydrate_mathlib.py .lake/packages/mathlib
shasum -a 256 -c SOURCES.sha256
lake build +FermionicReservoir.LocalizedPureReservoir
lake env lean FermionicReservoir/LiteralReservoirAxioms.lean
```

The source-only hydrator checks the public revision and exact inputs, then regenerates
ten source aliases and one credited trig adaptation; it uses no private checkout,
prebuilt proof objects, or logs. See [third-party notices](THIRD_PARTY_NOTICES.md).
If desired, `lake exe cache get` after hydration can obtain Mathlib's public cache
before the build. The last command prints the literal statement and its transitive
axioms; the expected core axiom set is `propext`, `Classical.choice`, `Quot.sound`.
[`REPLICATION_MANIFEST.json`](REPLICATION_MANIFEST.json) records the exact theorem and
source pins.

The exact theorem and axiom result were checked using the stated versions. The source
bundle was checked for byte-for-byte closure and successful provider regeneration
separately; it has not been cold-built as a standalone Lake project.
