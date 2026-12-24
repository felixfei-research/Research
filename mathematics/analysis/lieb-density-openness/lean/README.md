# Finite-spin sewing and exact density repair

This [paper](../lieb-density-openness.pdf) supplement verifies the
repair construction in the original spin register. It proves the mass
split, absence of interference, simultaneous spin-position exchange,
and exact almost-everywhere density repair for a filler satisfying the
stated support, density, and integrability hypotheses.

It does not construct the Sobolev filler or prove joint continuity,
openness, or the fibration statement. The main declaration is
`LiebFiniteSpinSewing.exact_repair_density_ae`.

## Replay

Use the committed Lean 4.24.0 toolchain and Lake lockfile:

```sh
lake exe cache get
lake env lean -j 1 -M 1200 LiebFiniteSpinSewing.lean
```

The four included axiom audits use only `propext`,
`Classical.choice`, and `Quot.sound`. `SHA256SUMS` pins the
proof source and replay inputs.

## Actual residual and localized Harriman determinant

Nineteen additional proof sources and 55 combined native axiom checks
verify substantial parts of Lemmas 3–4. The existing finite-spin sewing
source remains unchanged.

- Lemma 4: the literal slack factors, spin-summed component partition,
  residual identity (4), integrated mass loss, the prescribed small-slack
  and filler scales, positive-fiber derivatives and weighted gradient
  bounds, and the actual residual-gradient dominated-convergence argument.
- Lemma 3: the cumulative coordinate and integer Fourier moments,
  centered orthonormal Harriman orbitals, actual Slater determinant
  partial trace, exact real phase via reversal sign, pointwise chamber
  wall zero, derivative and normalized kinetic integrals, marginal
  energy bound, orbital directional derivative and energy, common-ball
  support and square-partition gradient budget, and countable Tonelli
  giving the signed square-norm filler's exact marginal.

The derivative estimates expose the differentiable representatives,
actual weak Sobolev chain and approximation conditions, and integrability
where required. The smooth lattice partition construction, Sobolev
trace gluing, full joint H¹ continuity of the filler and lift, physical
Poincaré/Hardy tube bounds, and the topological claims remain separate.
The complete theorem is **not** claimed as formally verified.

[Native audit](native-audit-slack-harriman.json) ·
[Build order](BUILD-ORDER-SLACK-HARRIMAN.txt)

```sh
shasum -a 256 -c SHA256SUMS
lake env sh -c 'set -e; export LEAN_PATH="$PWD:$LEAN_PATH"; while IFS= read -r f; do lean -j 1 -o "${f%.lean}.olean" "$f" || exit 1; done < BUILD-ORDER-SLACK-HARRIMAN.txt; lean AuditLiebActualFullR123.lean'
```
