# Quenched coexistence on the Gaussian Nishimori line

This Lean development verifies **Theorem 2** of [the manuscript](../proof.md). For every \(1<\alpha<2\) there is a finite \(\beta_0(\alpha)>0\) such that, for every \(\beta\ge\beta_0(\alpha)\) and almost every realization of the independent Gaussian couplings
\[
 J_{ij}\sim N\!\left(4\beta |i-j|^{-\alpha},\;4 |i-j|^{-\alpha}\right),
 \qquad i<j,\quad i,j\in\mathbb Z,
\]
there are two distinct, spin-flipped quenched Gibbs probability measures. The second Gaussian parameter above is the variance. Their spatial mean limits exist almost surely and are strictly positive and strictly negative, respectively. The signed exterior fields at every site converge almost surely in symmetric distance-cutoff order. The Gibbs equations hold simultaneously for every finite block and every block assignment, as equality of the full exterior Borel measures.

The proof constructs the genuine translated free-box limit, verifies its Gaussian gauge law and uniform pair lower bound, and takes the limit of the exact finite Gibbs identity using summable variances of the signed distance tails. It disintegrates the full exterior-measure identities, proves the disorder shift zero-one law, and conditions on the invariant magnetization phases. It does not assume absolute summability of the sample couplings, and makes no claim at \(\alpha=2\) or off the Nishimori line.

The main Lean declaration is `NishimoriCoexistence.nishimori_quenched_coexistence`. The audit also exposes the exact Gibbs specification, disorder law and phase events. Replay with Lean 4.24.0 and the prepared locked Mathlib dependencies:

```sh
NASH_VERIFIED_BASELINE_PATH=/path/to/verified/modules \
  ./verify.sh /path/to/Research /path/to/.lake/packages
```

The verifier stages files in disposable scratch and does not change the checkout or prepared dependencies. `UPSTREAM.tsv` pins each preceding source in official `Research` revision `914e6a6878e47460bd2c8da2ba23313ebc92aeee`. For normal replay, set `NASH_VERIFIED_BASELINE_PATH` to colon-separated directories containing the **independently built** exact preceding sources and their matching OLeans. In that mode the verifier checks the upstream source blobs and builds only this supplement. To explicitly rebuild the pinned predecessor modules in freshly created scratch, including the generic compact-limit infrastructure, use `NASH_REBUILD_BASELINE=1` instead. Both modes audit the actual theorem and its key quenched and ergodic steps.
