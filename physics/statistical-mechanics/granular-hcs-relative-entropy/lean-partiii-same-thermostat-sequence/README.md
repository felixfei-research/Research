# Constant-thermostat initial sequence and entropy increase

Theorem `GranularLocal.actual_partIII_same_thermostat_sequence` formalizes
the joint initial-data and positive right-slope conclusions of Part III,
Eqs. (3)–(4), under the indicated physical input estimates. It uses the
same radial velocity density in both statements: the normalized shell
with mass `exp(-λR)`, the dilated filler with amplitude `exp(-2λR)`,
and the two exact compact mass and quadratic-energy corrections.

The sequence is eventually smooth, positive, radial and mass one,
has zero momentum and the reference quadratic energy, and equals the
reference outside a compact set for each member. It converges in one
positive exponential weighted L¹ norm, in every fixed Sobolev order
using the squared L² sum of the actual Cartesian derivative components
(counting ordered indices), and in relative entropy. The same weak log
history, retained in the Lean conclusion, has an explicit positive
eventual right entropy slope. There is no entropy chain rule assumption.

Inputs include the original positive smooth radial HCS reference and
its logarithmic tail bound, two compact smooth radial correction
profiles with distinct second moments, the radial filler profile,
Part III §5 bounds on the background collision-plus-fixed-drift
remainder, and the local integrated weak log history of §6. The theorem
does not construct the HCS, solve the Boltzmann Cauchy problem, or prove
the near-elastic attraction result. The witness-preserving refinements
`GranularNamedDini` and `GranularNamedHistory` adapt the corresponding
arguments in the [constant-thermostat slope supplement](../lean-constant-thermostat-dini/)
to retain their input weak history in the output.

Replay with Lean 4.24.0 and the pinned revisions in
`lake-manifest.json`, with built Mathlib dependencies:

```sh
bash verify.sh /path/to/.lake/packages
```

The runner verifies the exact public companion sources, rebuilds in a
fresh directory, and prints all three statements and their axiom lists.
