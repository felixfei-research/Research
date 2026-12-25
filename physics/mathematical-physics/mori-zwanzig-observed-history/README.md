[Research](../../../README.md) / [Mathematical physics](../README.md) · [All papers](../../../catalog/index.md)

# Mori–Zwanzig reduction: exact observed-history dynamics and memory cutoffs

Felix Dongting Fei · December 17, 2026

[**Paper**](proof.pdf) · [LaTeX](proof.tex) · [Proof](proof.md) · [BibTeX](citation.bib)

For conditional observations of Hamiltonian flows, a closed causal equation governs the observed history even when the ordinary Dyson identity fails. A criterion for each residual determines when the identity holds, including for Sobolev data under compact smooth submersions.

[Givon, Hald and Kupferman](https://doi.org/10.1007/BF02786691) identified an abstract obstruction to orthogonal dynamics. Two Hamiltonian examples distinguish failure of the orthogonal generator from failure of the Dyson identity despite the existence of an orthogonal unitary group.

For finite-dimensional responses with the stated decay and regularity, persistent memory modes determine whether cutting off the entire memory kernel converges uniformly in time. A separate positive finite-state construction approximates stationary finite-cell responses without claiming to reproduce an exact imaginary-axis pole.

Exact replay scripts: [sheet and interface data](verify-mz-sheets-v1.js) and [positive block models](verify-mz-block-v1.js). Run each with Node.js; the scripts check finite algebraic identities, not the analytic theorems.

<a name="formalization"></a>
<details>
<summary>Scope of individual Lean arguments</summary>

Lean proofs: [finite word-refresh identities](lean/) · [finite stationary CTMC resolvent obstruction (§7.4)](lean-ctmc-obstruction/) · [finite CTMC positive completion and correlation identity (P.2–P.3)](lean-positive-completion/) · [hidden time-reversal involution (P.5)](lean-positive-completion/REVERSAL.md) · [concrete conditional-operator error bound (P.6)](lean-positive-completion/P6-OPERATOR.md). These supplements do not formalize the entire paper.

[Lean: worst-cell two-time conditional total-variation bound](lean-positive-completion/TOTAL-VARIATION.md). This is not a bound on path laws.

[Lean: minimum complex realization dimension for supplied modes (§6.3)](lean-minimum-dimension/) · [Lean: constructive tolerance and state-count upper bound (§7.1)](lean-positive-completion/STATE-COUNT.md).

[Lean: all-time finite-sample error bound (§7.2)](lean-positive-completion/FINITE-SAMPLE.md) for a known positive marginal and independent whole blocks. The bound concerns the stationary two-time response, not path laws.

[Lean: local positive residue at a given singular imaginary-axis point (§6.1)](lean-local-positive-residue/). For the actual compressed Laplace response, this proves a simple local memory pole with a nonzero positive semidefinite residue whose range is the response kernel. It does not prove global pole counting or a time-domain cutoff theorem.

The Lean supplements verify the [finite pole catalogue and isolating strip](lean-local-positive-residue/POLE-STRIP.md), the [analytic remainder after pole subtraction](lean-local-positive-residue/ANALYTIC-REMAINDER.md), and the [uniform fourth-order high-frequency estimate](lean-local-positive-residue/HIGH-FREQUENCY.md) for the compressed contraction response under the stated decay and regularity hypotheses. These do not establish time inversion or a cutoff theorem.

Lean verifies the [continuous memory kernel and its exact Laplace transform](lean-local-positive-residue/TIME-DOMAIN.md) and the [resolved Volterra equation](lean-local-positive-residue/VOLTERRA.md). The [raw sharp-cutoff result](lean-local-positive-residue/RAW-CUTOFF-DICHOTOMY.md) proves uniform all-time convergence exactly when there are no imaginary-axis poles. The [pole-preserving cutoff](lean-local-positive-residue/CORRECTED-CUTOFF.md) instead keeps all pole terms and truncates only the fast part, giving uniform exponential convergence even when poles are present.

[Lean: fast-memory derivative bounds (M.6)](lean-local-positive-residue/FAST-MEMORY-DERIVATIVES.md) verifies exponential decay of the actual fast memory kernel and its first two time derivatives in the induced Euclidean operator norm for nonnegative times.

[Lean: explicit Gram lower bound for raw cutoff error (M.12)](lean-local-positive-residue/GRAM-CUTOFF-BOUND.md) verifies the moving-window lower bound in Euclidean operator norm when the actual pole catalogue is nonempty, under the stated hypotheses.

[Lean: weighted pole-preserving cutoff bounds (M.9)–(M.10)](lean-local-positive-residue/WEIGHTED-CUTOFF.md) verifies both weighted operator-norm estimates and the discounted fast-tail bound for the actual corrected cutoff, which keeps all poles. It does not give these estimates for the raw cutoff.

[Lean: finite Bernstein rollout (§6.3)](lean-local-positive-residue/BERNSTEIN-ROLLOUT.md) verifies the actual finite linear model's state count and weighted all-time O(1/n) response error under the stated assumptions. It does not give a path-law approximation or noisy-data recovery.

[Lean: real Bernstein realization (§6.3)](lean-local-positive-residue/REAL-BERNSTEIN-ROLLOUT.md) derives conjugate pole and residue pairing from the stated real semigroup symmetry and proves the real state count and exact trajectory agreement with the specified complex model. The weighted error estimate is verified separately.

[Lean: positive block frequency bias (P.14)](lean-positive-block-frequency-bias/) verifies the uniform compact-set O(T⁻²+√h) bound for the exact-lag block formula under the stated decay and Lipschitz assumptions. It does not establish the pole-cluster result (P.15).

[Lean: positive block pole clusters (P.15)](lean-positive-block-pole-cluster/) verifies local determinant zero counts with multiplicity, a bound on the cluster radius about the shifted frequency, and convergence of the summed residues for the exact-lag block model under the stated assumptions. It does not establish global pole counts or simplicity of individual approximate poles.

Lean verifies the raw range criterion (R.1) for hidden data ([necessity](lean-raw-range-necessity/), [sufficiency](lean-raw-range-sufficiency/)) and the [raw all-ambient lift and path (R.3)](lean-raw-ambient-sufficiency/). For the original Bochner Dyson equation, see [hidden-data necessity](lean-dyson-necessity/) and [sufficiency](lean-hidden-dyson-sufficiency/) with (R.2), and [all-ambient necessity](lean-ambient-dyson-necessity/) and [sufficiency](lean-ambient-dyson-sufficiency/) with the observed-range condition. The finite-observation proofs cover [feedback evolution (H.1)–(H.3)](lean-feedback-lemma41/), the [closed history equation (H.4)](lean-observed-h4/), and [reconstruction (H.5)](lean-observed-h5/) for observed initial data in the original generator domain. The [P.12 bound](lean-p12-graph/) and [uniqueness addendum](lean-p12-universal/) concern zero-initial histories.

</details>

<!-- proof packages -->

## Lean

<details>
<summary>28 proof packages</summary>

- [Finite word refresh and stationary lags](lean/README.md)
- [Theorem 1: all-ambient-data necessity and the raw lift formula](lean-ambient-dyson-necessity/README.md)
- [Theorem 1: Dyson sufficiency for ambient initial data](lean-ambient-dyson-sufficiency/README.md)
- [No imaginary-axis zero of the observed finite Markov resolvent](lean-ctmc-obstruction/README.md)
- [Theorem 1: necessity of the Dyson admissibility criterion](lean-dyson-necessity/README.md)
- [Auxiliary graph feedback evolution with finite-dimensional observations](lean-feedback-lemma41/README.md)
- [Unrestricted causal feedback on the original generator graph](lean-feedback-unrestricted/README.md)
- [Theorem 1: Dyson sufficiency for hidden initial data](lean-hidden-dyson-sufficiency/README.md)
- [Positive residues of the observed memory symbol](lean-local-positive-residue/README.md)
- [Exact minimal auxiliary dimension for persistent memory modes](lean-minimum-dimension/README.md)
- [The closed observed equation for a finite-dimensional observation space](lean-observed-h4/README.md)
- [Full integrated reconstruction for finite-dimensional observations](lean-observed-h5/README.md)
- [Exact observed evolution and integrated reconstruction on a closed observation space](lean-observed-unrestricted/README.md)
- [Weighted Sobolev Stability of Causal Mori–Zwanzig Histories](lean-p12-graph/README.md)
- [Uniqueness and Universal Sobolev Stability of Zero-Initial Mori–Zwanzig Histories](lean-p12-universal/README.md)
- [Uniform local frequency bias of the positive block model](lean-positive-block-frequency-bias/README.md)
- [Positive block pole clusters](lean-positive-block-pole-cluster/README.md)
- [Finite positive completion for observed histories](lean-positive-completion/README.md)
- [Primitive recovery and uniform hidden-orbit convergence](lean-primitive-recovery-unrestricted/README.md)
- [Theorem 1: raw-equation sufficiency for ambient initial data](lean-raw-ambient-sufficiency/README.md)
- [Theorem 1: necessity of the original-domain range criterion](lean-raw-range-necessity/README.md)
- [Theorem 1: raw-range sufficiency](lean-raw-range-sufficiency/README.md)
- [Actual maximal-accretive memory graph](lean-reduced-memory-unrestricted/README.md)
- [The single-datum criterion with finite observations](lean-single-datum-criterion/README.md)
- [Exact single-datum criterion on an arbitrary closed observation space](lean-single-datum-unrestricted/README.md)
- [Ordinary and singular forces for the minimal orthogonal flow](lean-singular-force-criteria/README.md)
- [Uniform limits of the initialized orthogonal histories](lean-singular-force-limit/README.md)
- [Unrestricted hidden-orbit and singular-force limits](lean-singular-force-limit-unrestricted/README.md)

</details>

<!-- /proof packages -->
