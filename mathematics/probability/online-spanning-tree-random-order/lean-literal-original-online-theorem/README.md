# The shared limit for online spanning trees

This Lean supplement formalizes the theorem in [the manuscript](../proof.md). The rank-only random-order model and the physical Poisson model have the same finite limiting expected cost, with independent policy randomization allowed in each model.

- `literal_original_online_theorem_independent_seeds` proves convergence in both models, the stated control-value enclosure with (h=1-η) and (A=4/η), and vanishing width under the stated parameter limits.
- `literal_online_rational_enclosure` gives certified rational time and control meshes for the same continuous control value at any positive rational tolerance.
- `literal_seeded_poisson_value_at_most_four` proves the finite unit-horizon Poisson bound (F_n≤4) for (n≥2).

The random-order proof distinguishes observed arrival ranks from unobserved clock times. The Poisson proof uses unbounded prices, the offered mark, and counts strictly before its arrival. The horizon transport used in the lower comparison is formalized; this supplement does not claim the separate reverse transport, an offline equivalence, or a numerical value of the limit.

## Verification

From this directory, run:

```sh
./verify.sh /absolute/path/to/prepared/.lake/packages
```

Use Lean 4.24.0 and the prepared dependency revisions in `DEPS-PINS.txt`. `BuildPlan.tsv` specifies the exact 265-module source closure and order, including 135 unchanged modules from the four sibling supplements listed in `PROVIDERS.tsv`. The verifier checks both source hashes, builds in a temporary directory, and audits the 19 named declarations. Set `PREFLIGHT_ONLY=1` to check sources and dependencies without a project build.
