# FA-1f: high-probability vacancy in a smaller line ball

This formalizes equation (3) of the existing manuscript
`mathematics/probability/fa1f-local-equilibrium-all-densities/proof.md` at
public `914e6a6878e47460bd2c8da2ba23313ebc92aeee`, blob
`53f5a9cd1122f4bdf66b9fcc6dc8528071f9be3d`.

For any real vacancy density 0 < q < 1, there are positive a, ε, c, C, L₀
depending only on q such that for every real L ≥ L₀, every integer center
j, and every deterministic configuration on the whole integer lattice, a
vacancy anywhere within distance (1+ε)L of j guarantees that the probability
of the entire ball B_L(j) being healthy at time aL is at most C exp(−cL).
B_L(j) denotes its exact integer sites, with floor applied to L. The bound
is uniform in all other initial bits, and the statement concerns the actual
infinite line cylinder law obtained from common-clock finite exhaustions.

The proof constructs the coordinate-correct absolute line process, then
proves genuine same-clock locality for its finite approximants. A
disagreement has to realize an explicit ascending or descending prescribed
clock sequence. The exact iid finite-clock count and Poissonization give a
uniform size-independent 2 t^d/d! locality budget. The tracked physical
vacancy for an inner seed moves to a furnishing neighbour only on healing,
and its predictable clock count has the uniform rate-(1−q) exponential
bound. The proof passes this ball event through the infinite line limit.

For an outer seed, the proof cuts the configuration to a true finite
extremal vacancy on one side. It proves all-time intertwining between the
absolute-line Feller law and the actual independently marked front law:
first exact generator powers on expanding cylinders, then a uniformly
summable short-time Taylor bound, then strong continuity and actual
semigroup composition. Applying the independently established marked
lower and upper tails to bounded tests confines the extremal vacancy in
a strip except with exponential error. The finite-speed comparison
transfers detection of a vacancy in that strip to the true configuration.
Reflection handles the other side. This uses an inequality between
bounded events of one reconstructed layout, and same-clock locality for
the full and cut initial states; it does not assume a joint law of
separately constructed left and right front trajectories.

Endpoint: `FA1FLine.actual_line_one_vacancy_to_dense_seed`.
This does not give the multiscale iteration or the finite-ring mixing or
final local equilibrium of Theorem 1; it does not prove a front LLN or CLT.
The exterior/initial trace can be arbitrarily long or irregular.

The [published right-front supplement](https://github.com/felixfei-research/Research/tree/38145e4087161a01ebdcbdd29c954de774d95c68/mathematics/probability/fa1f-local-equilibrium-all-densities/lean-actual-front-ballistics)
and its exact public Gibbs imports are reused without modification. There are no extra external probabilistic
or density hypotheses for the displayed equation-(3) statement.

Here "the ball is healthy" means all its sites are healthy, equivalently
the ball contains no vacancy. Thus this endpoint guarantees at least one
vacancy with high probability, not positive density of vacancies.

Replay with official Lean 4.24.0 (compiler 797c613eb9b6d4ec95db23e3e00af9ac6657f24b)
and the prepared exact dependency checkouts in DENSE-DEPENDENCIES.tsv.
Set `LEAN_PACKAGES` to the prepared dependency checkouts with compiled
library artifacts. Set `PUBLIC_RESEARCH_CHECKOUT` to a public Git checkout
containing immutable commit `38145e4087161a01ebdcbdd29c954de774d95c68`, then run:

```sh
LEAN_PACKAGES=/path/to/.lake/packages \
  PUBLIC_RESEARCH_CHECKOUT=/path/to/Research bash verify-dense-seeds.sh
```

The manifest pins 169 already-public provider sources (the original 80
Gibbs dependencies, 88 published right-front files and the original
`FA1FFrontEntropy.lean`) and 28 local source/audit files, preserving the
exact compile order. The runner reads public Git objects and checks each
source hash, compiles only in disposable scratch, verifies tracked dependency
cleanliness and versions before and after, and checks the named theorem
axiom reports. The author checked the exact Lean sources and audit. This
revised replay recipe was checked statically; no independent clean replay
is claimed.
