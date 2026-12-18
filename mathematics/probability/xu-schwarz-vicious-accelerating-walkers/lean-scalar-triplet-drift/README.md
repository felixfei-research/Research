# Xu–Schwarz reciprocal scalar slope and strict triplet drift

Lean proves the strict reciprocal logarithmic velocity slope inequality in
Eq. (5) of the published proof, for the scalar positive smooth profile
characterized by its printed ODE and the two Tricomi integral branches
with arbitrary positive branch constants. It also proves positivity of
the signed triplet cross-drift sum for the variance-two pair factors at
every finite collection of strictly ordered positions with at least three
walkers. The derivatives and signed curvature tails follow from the
actual normalized Gamma integrals, followed by the global Riccati
no-crossing proof. Neither slope convexity nor monotonicity is assumed.

The endpoint does not construct the stochastic killed harmonic, prove the
generator reindexing or stopped Itô identity, or assert a persistence
exponent. The incumbent finite combinatorial sum `XuTriple.lean` is pinned
by its public Git blob, not copied into this package. No Virasoro source
or artifact is imported: parameter differentiation uses Mathlib directly.

The original manuscript is `proof.md`, blob
`60b398ffdd232c5285cfaf72408114869cda3c97`, at the officially published
`mathematics/probability/xu-schwarz-vicious-accelerating-walkers`.
For fresh proof-output replay use Lean 4.24.0 and the prepared official
dependency cache matching the incumbent manifest in that directory:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh \
  /absolute/path/to/official/xu-schwarz-vicious-accelerating-walkers/lean \
  /absolute/path/to/.lake/packages
```

The author checked the ordered modules and named audit incrementally in
isolated Mac scratch against the locked official dependencies. The
portable full replay runner is separate from that author evidence.
