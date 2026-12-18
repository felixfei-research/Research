# Uniform two-end deterministic dissipation

This supplement formalizes Part I, §2, equations (6)–(8) of
[the manuscript](../proof.md). For the actual scaled homogeneous
oscillator path under (5), with chain index \(N\ge1\), \(k>1\), bounded
real end frictions, and initial scaled energy in \([1/2,2]\), it
proves the uniform window lower bound
\[
\int_0^1 \bigl(|y_0(t)|^2+|y_N(t)|^2\bigr)\,dt
\;\ge\; c\,\varepsilon^{2\lfloor N/2\rfloor}
\]
for all sufficiently small positive \(\varepsilon\), uniformly for
\(0\le\tau\le1\). The finite-path theorem uses actual local classical
solutions on the window. It does not construct those solutions or
assert any stochastic, semigroup, spectral, or relaxation result.

The proof differentiates (5) to the weighted velocity equation (6),
derives the energy identity and uniform initial floor, and proves
(7) by Grönwall, Arzelà–Ascoli and propagation from both ends. At a
site whose limiting profile is zero its bounded diagonal term
vanishes uniformly, so a weak-* limit of diagonals is unnecessary.

With Lean 4.24.0 and the prepared dependencies listed in
`DEPENDENCIES.txt`:

```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/.lake/packages
```

The runner checks the two unchanged published siblings at official
commit `6548742bc92dacea48e29dffa683841479af22fc`:
`../lean-finite-breather-tails/HairerBreather.lean` (primitive)
and `../lean-breather-tangent/HairerBreatherParam.lean`
(scalar pinning derivative). It builds in disposable scratch and
prints the theorem statements and axiom audit.
