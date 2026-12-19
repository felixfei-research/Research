# Part V: the unfolded energy Poisson limit

This supplement formalizes the original energy argument in [Part V,
Sections 6–7](../proof.md#6-the-independent-points). Its main theorem
`LifshitzEnergy.actual_lifshitz_partV_unfolded_energy_poisson`
uses the full ordered physical spectrum, including multiplicities, and
unfolds with the given, unmodified IDS. The checked conclusions are:

- The joint Laplace transforms of counts in every finite disjoint family
  of bounded positive energy intervals converge to the transforms of
  independent Poisson variables of means equal to the interval lengths.
- No mass accumulates at the unfolded origin.
- The probability of a repeated true eigenvalue in any bounded unfolded
  range tends to zero.

The proof derives the true IDS brackets from the physical generalized
inverse calibration, multiplies the exact independent block factors,
and transfers the result to the full spectrum by the ordered min–max
bounds, boundary strips, and the good event. It does not assume
independent true eigenvalues or count convergence. The single-variable
Poisson Laplace transform is verified against Mathlib's Poisson mass
function. The conventional interval-count criterion identifies this
observable convergence with the energy point-process limit; the vague
topology and the generic criterion are not constructed in Lean here.

Inputs are the physical cutoff and block calibration of (3) and (18),
block independence and the vanishing maximal block probability, the
near-identity IDS modulus (19), and the preceding high-probability
direct-sum good event and one-sided IMS/min–max inputs of Section 5.
The bounds use one block label per shifted low level and an ordered
trial-space bound, not (20) or the matching conclusion as hypotheses.
The two cutoff parameters may be separated by the indicated gap in the
shifted energy variable. Finite-volume local finiteness and measurable
ordered energies are also explicit. No continuum operator construction,
proof of the S/T rate inputs, or spatial/eigenfunction Poisson refinement
is included.

Replay with Lean 4.24.0 and the pinned built Mathlib dependencies:

```sh
bash verify.sh /path/to/.lake/packages
```
