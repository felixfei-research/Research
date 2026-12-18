# A small-amplitude family at the natural BGK period

This follows the construction in Part I, §4, of [Critical-regularity BGK waves for the periodic Vlasov–Poisson equation](../proof.md#4-realization-by-a-smooth-exact-wave-of-the-prescribed-minimal-period) (blob `7f40552c2156f53d12da287948456783058045bc`). For a strictly positive mass-one Schwartz profile (g), constant near zero with positive dielectric integral (Lambda(g)), the theorem `BGKEnergyOrbit.actual_weighted_L1_wave_family` gives classical waves for every sufficiently small positive amplitude (a). The unscaled nonzero fields have minimal periods (P(a)\to T=2\pi/\sqrt{\Lambda(g)}). Equation (9) sends each unscaled wave to a classical wave of actual minimal period (T). As (a\downarrow0),
```text
sup_x ∫ (1+v²) |F_a(x,v) − g(v)| dv → 0,
sup_x |E_a(x)| → 0.
```
In Lean this is formulated as an eventual inequality for every spatial (x), without invoking existence of a maximizing point. It does not claim (W^{2,p}) convergence, the critical-density approximation or stability.

The exact [public prescribed-period source package](https://github.com/felixfei-research/Research/tree/90bdf98a3c8b1c0f04b7528fa4b13248b1246590/mathematics/partial-differential-equations/critical-regularity-bgk-waves/lean-classical-prescribed-period) is a read-only provider. Replay with the official Lean 4.24.0 binary and its prepared, exact locked dependencies:
```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/lean-classical-prescribed-period /absolute/path/to/.lake/packages
```
The runner checks that provider's exact 22 files, all nine locked dependency revisions, and the local source hashes. It compiles the original modules and these add-on modules in temporary output and prints the named theorem with its axiom audit. No installation, tracking changes, or previous project OLeans are needed.
