# Classical Vlasov–Poisson waves from a flattened Schwartz profile

This supplements Part I, §4, of [Critical-regularity BGK waves for the periodic Vlasov–Poisson equation](../proof.md#4-realization-by-a-smooth-exact-wave-of-the-prescribed-minimal-period) (manuscript blob `7f40552c2156f53d12da287948456783058045bc`). Given a strictly positive Schwartz profile of integral one, constant in a neighborhood of zero and with positive dielectric integral `∫ g′(v)/v dv`, the proof constructs a nonzero, spatially nonconstant classical stationary wave with any prescribed positive minimal spatial period. In the manuscript the prescribed period is (2π/√Λ(g)); the exact period rescaling works for any positive target period, but no nearness to the input is asserted for a different target. The wave satisfies the electron-sign Vlasov–Poisson equations with actual velocity integrals, joint (C^1) regularity of the distribution and (C^1) regularity of the field, finite weighted velocity integrals, zero field mean and exact period neutrality. Minimal period is proved for the electric field itself.

The proof uses the two signed energy branches with their common plateau, derives the density response and its derivative from the Schwartz bounds, and constructs the periodic orbit with the signed square-root potential coordinate and the inverse angular clock. The proof does not establish the (W^{2,p}) or weighted (L^1) convergence in §4, the critical density approximation of §§2–3, linear stability, or the full theorem(s) of the manuscript.

Run with an official Lean 4.24.0 binary and prepared exact dependencies matching the bundled manifest:
```sh
LEAN_BIN=/absolute/path/to/lean bash verify.sh /absolute/path/to/.lake/packages
```
The verifier checks source hashes, pinned dependency revisions and checked-out tracked files, compiles the exact ordered proof modules into a temporary directory, and prints the theorem and axiom audit. No dependency installation or repository mutation is used.
