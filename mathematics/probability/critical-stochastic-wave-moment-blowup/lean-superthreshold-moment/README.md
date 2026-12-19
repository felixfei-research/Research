# Lean: superthreshold moment blowup for the critical stochastic wave equation

This supplement verifies the superthreshold direction of the theorem in
[the manuscript](https://github.com/felixfei-research/Research/blob/338d528f166cc6bca91eb287eab470e293e80211/mathematics/probability/critical-stochastic-wave-moment-blowup/proof.tex).
For every real `p ≥ 2` and every spatial point in dimension three, the
`L^p` norms of the finite Skorohod-chaos truncations tend to infinity if
`t > sqrt(2)/(theta (p-1) sqrt(mathcalM))`. The endpoint is
`CriticalWave.actual_critical_wave_superthreshold`. The theorem includes
the already known `p = 2` superthreshold case. It asserts neither the
subthreshold conclusion nor any conclusion at equality.

The proof takes the original finite normalized Wiener-chaos expansion with
the Wick exponential-vector expansion and degree-orthogonal Wiener
isometry, the ordered spherical wave-kernel contraction formula, and the
usual finite Gaussian-chaos integrability as named inputs. It derives the
actual pairing by cancellation of the factorial, computes the tilted
Gaussian norm using the Gaussian moment-generating function, and identifies
the pairing limit with the existing deterministic displacement series. The
spectral representation of the original self-adjoint `Delta + V` on the
normalized smooth test, its Rayleigh integral identity, and its agreement
with the velocity Duhamel wave are external classical inputs. Positive
spectral mass above the chosen level, exponential growth of the physical
wave at an available point, and the affine three-dimensional wave and
tilt-energy scaling are derived. The usual Sobolev-to-smooth-test
variational identification and the positive finite variational value are
explicit inputs; the proof chooses a true normalized test and a strict
positive spectral rate at the printed threshold. The tilt is fixed before
passing to the chaos limit. White noise, the Skorohod integrals, and the
self-adjoint spectral representation are not constructed by this supplement.

## Reproduction

Use the toolchain and Mathlib revision listed here and a compiled Mathlib
checkout. Set `MATHLIB_ROOT` to that checkout, and set `LEAN_PACKAGES_DIR`
if the compiled dependency packages are stored separately. Run `./verify`
from this directory alongside the unchanged paper directory `lean/` (or
set `WAVE_REFERENCE_DIR` to the exact public provider). The provider
`BCCWave.lean` is checked against the pinned Git blob and built in the
same disposable scratch directory as the new modules.
