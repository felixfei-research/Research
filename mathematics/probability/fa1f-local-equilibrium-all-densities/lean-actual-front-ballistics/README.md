# FA-1f: actual uniform ballistic right front

The formal result is the right-front endpoint estimate of Lemma 1 for the constructed moving-front generator law in the public manuscript
`mathematics/probability/fa1f-local-equilibrium-all-densities/proof.md` at commit
`914e6a6878e47460bd2c8da2ba23313ebc92aeee`, manuscript blob
`53f5a9cd1122f4bdf66b9fcc6dc8528071f9be3d`.

The declaration `FA1FFront.actual_right_front_uniform_ballistic_lower_tail`
states: for every vacancy density `0 < q < 1`, there are `b,c,C > 0`, independent
of the initial front environment, such that for every real `t ≥ 0` the
probability of `X_t - X_0 ≤ bt` is at most `C exp(-ct)`. Lean index 0 is
the bit at distance 1 behind the pinned rightmost vacancy. There is no bound
on the initial layout to its left. The position increment in the event is the
integer sum of the actual physical shift marks, not a drift integral. Push
increments the rightmost coordinate by 1. Pop decrements it by 1 if that bit
is vacant and does nothing otherwise. Local interior refreshes leave the
rightmost coordinate unchanged. The initial absolute site (X_0) does not
enter the displacement law.

Modules and dependencies:
- The stationary entropy argument, exact conditioned block balances and
  genuine extremal decorrelation give positive drift. Selection over all
  stationary probabilities and empirical laws of the actual front process
  give uniform expected advance, rather than a supplied drift premise.
- `FA1FFiniteUniformTilt.lean` and `FA1FFiniteChernoff.lean` prove negative
  MGF contraction and the literal finite marked event at all real times,
  including the remainder of one time block.
- `FA1FInteriorOnly*.lean` construct the strongly continuous positive unital
  interior Feller semigroup from genuine pinned finite-prefix generators.
  `FA1FInfiniteAttemptMark.lean` and `FA1FInteriorAttemptClock.lean`
  specify the independent unit-rate boundary attempt component and true
  integer shift actions. `FA1FMarkedAttemptSeries.lean` integrates successively
  over the ordered attempt times, including failed pop attempts, and
  `FA1FMarkedAttemptLaw.lean` proves normalization, absolute convergence
  for bounded tests, and convergence of finite-prefix laws at the actual
  lower-tail test.
- `FA1FMarkedPoissonClockAlgebra.lean`, `FA1FMarkedDuhamelSeries.lean`,
  `FA1FMarkedPoissonExp.lean`, and `FA1FExactMarkedPoisson.lean` identify the
  finite clocks independently through the bounded full marked generator.
  `FA1FMarkedExactTransfer.lean` proves equality of finite physical Poisson
  words and independent ordered boundary attempts, and transfers the actual
  displacement estimate to the infinite environment. It does not postulate
  a representation/equality of laws of two processes.
- The formal endpoint refers to the infinite moving right-front endpoint law
  constructed from the pinned Feller interior segments and physical
  independent attempts. It does not separately construct a common two-sided
  site-clock sample space or prove a coupling of entire trajectories on it.
  The printed left-front reflection, finite-ring comparison and local-
  equilibrium headline after Lemma 1 have not been checked in this endpoint.

The author run used Lean 4.24.0, compiler commit
`797c613eb9b6d4ec95db23e3e00af9ac6657f24b`, Mathlib
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Imported generic compact-space
Riesz/ultralimit machinery is the already public Gibbs provider
`physics/statistical-mechanics/exact-gibbs-fit-divergence/lean-dlr-dobrushin-comparison/GibbsGenericCompact.lean`
blob `2bdb90881247670c68479c2c95b96ea293723bf8` at the same public commit,
with its exact pinned transitive imports. No model-specific Gibbs
hypothesis is used for the FA-1f endpoint. The audit reports only
`propext`, `Classical.choice` and `Quot.sound`.

To replay, point `LEAN_PACKAGES` to prepared official clean package checkouts
and `PUBLIC_RESEARCH_CHECKOUT` to a Git clone containing the public commit
above. Run `bash verify-front-ballistics.sh` with official Lean on PATH
(or set `LEAN`). The manifest recursively covers 88 front/check files and
81 already-public provider files with exact Git blob IDs, in compile order.
The runner builds only into disposable scratch, verifies the tool and
dependency pins before and after, and does not fetch, edit, or update a cache.
The author checked the exact proof sources and named audit with prepared dependencies. This revised public replay recipe was checked statically; no independent clean replay is claimed.
