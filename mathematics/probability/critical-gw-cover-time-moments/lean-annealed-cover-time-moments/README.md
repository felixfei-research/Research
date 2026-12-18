# Annealed cover and return moments on conditioned Galton–Watson trees

`GWCover.actual_gw_annealed_both_clocks_same_limit` formalizes the uniform-integrability and moment-convergence argument of [Cover-Time Moments of Critical Galton–Watson Trees with Finite Variance](https://github.com/felixfei-research/Research/blob/b1bad9dd4ff9c26f8cedf2909abfa6e0a0bc8fad/mathematics/probability/critical-gw-cover-time-moments/proof.md). It uses the conditioned offspring-word law and the degree-normalized simple random walk started at the root, with optional first return to the root after cover. The clock variant uses the Erlang mixture: conditional on (k) completed steps, the rate-one holding-time total has the gamma law of shape (k), with zero at (k=0). With (N=n+1) vertices, the modeled normalized time is (sigma N^{-3/2}) times the completion time. For every real (p\geq1), the theorem gives finiteness of the limiting (p)-moment and convergence of the actual annealed (p)-moments.

The fringe local-CLT and critical survival estimates, conditioned height moments, Dudley and Ding–Lee–Peres comparison bounds are explicit inputs, together with weak convergence of the normalized rate-one clock laws from the cited CRT result of Andriopoulos, Croydon, Margarint and Ménard (Corollaries 1.3 and 1.5(b)). The weak-limit hypothesis is tied to the constructed clock measures. The proof constructs the common annealed step/clock coupling, proves its exact mean squared normalized difference and its decay to zero, and transfers the single weak input to the step laws. It does not construct the CRT or prove the external rate-one clock convergence. The classical independent-exponential-sum characterization identifies the modeled Erlang clock.

With native Lean 4.24.0 and a prepared project using the exact revisions in `lake-manifest.json` (including compiled Mathlib's gamma distribution, graph metric, and integration modules), run:

```sh
./verify.sh /path/to/official/critical-gw-cover-time-moments /path/to/prepared-lake-project
```

The first directory must provide the exact prior `lean/` and `lean-conditioned-fringe-identity/` files from the linked manuscript commit. The script checks these bytes and the pinned dependency commits, then builds the listed modules in scratch without changing the input checkout or cache.
