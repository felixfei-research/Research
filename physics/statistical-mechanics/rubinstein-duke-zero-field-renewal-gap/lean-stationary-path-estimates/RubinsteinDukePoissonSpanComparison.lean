import RubinsteinDukeWordSpanComparison
open Finset
open scoped BigOperators
namespace RubinsteinDuke

noncomputable def rdPoissonCurrentRangeSurvival (n:ℕ)(d t:ℝ)(S:Finset (Fin (n+1))):ℝ:=
    ∑' k:ℕ,rdPoissonMass (rdAttemptTotalRate n d*t) k*
      rdAttemptWordExpectation n d k (rdCurrentRangeFraction S (occDensity d*rdLength n))

noncomputable def rdPoissonWordHit (n:ℕ)(d t:ℝ)(bad:Finset (Fin (n+1))→Prop)
    [DecidablePred bad](S:Finset (Fin (n+1))):ℝ:=
    ∑' k:ℕ,rdPoissonMass (rdAttemptTotalRate n d*t) k*rdHitProbability n d bad k S

theorem rd_poisson_weighted_bounded_summable (lam:ℝ)(hlam:0≤lam)
    (F:ℕ→ℝ)(h:∀ k,0≤F k ∧ F k≤1):
    Summable (fun k=>rdPoissonMass lam k*F k):=by
  apply (rdPoissonMass_summable lam).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rdPoissonMass_nonnegative lam hlam k),abs_of_nonneg (h k).1]
  exact (mul_le_mul_of_nonneg_left (h k).2 (rdPoissonMass_nonnegative lam hlam k)).trans_eq (mul_one _)

theorem rd_poisson_word_mean_span_error (n:ℕ)(d t ε:ℝ)(hd:0<d)(ht:0≤t)(hε:0<ε)(hε':ε<occDensity d)
    (S:Finset (Fin (n+1))):
    |rdPoissonWindowSurvival n d t S-rdPoissonCurrentRangeSurvival n d t S|≤
      2*ε/occDensity d+rdPoissonWordHit n d t (rdBadConfiguration n d ε) S:=by
  let lam:=rdAttemptTotalRate n d*t
  have hlam:0≤lam:=mul_nonneg (rdAttemptTotalRate_pos n d hd.le).le ht
  let F:=fun k=>rdAttemptWordExpectation n d k (rdRankWindowFraction S)
  let G:=fun k=>rdAttemptWordExpectation n d k (rdCurrentRangeFraction S (occDensity d*rdLength n))
  let B:=fun k=>rdHitProbability n d (rdBadConfiguration n d ε) k S
  let e:=2*ε/occDensity d
  have hρ:0<occDensity d:=lt_trans hε hε'
  have hK:0<occDensity d*rdLength n:=mul_pos hρ (rd_length_pos n)
  have hF:∀ k,0≤F k ∧ F k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd.le k _ (rd_rank_window_fraction_bounds S)
  have hG:∀ k,0≤G k ∧ G k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd.le k _ (rd_current_range_fraction_bounds S _ hK)
  have hB:∀ k,0≤B k ∧ B k≤1:=fun k=>rdHitProbability_bounds n d hd.le _ k S
  have sF:=rd_poisson_weighted_bounded_summable lam hlam F hF
  have sG:=rd_poisson_weighted_bounded_summable lam hlam G hG
  have sB:=rd_poisson_weighted_bounded_summable lam hlam B hB
  have sE:Summable (fun k=>rdPoissonMass lam k*e):=(rdPoissonMass_summable lam).mul_right e
  have h:∀ k,|F k-G k|≤e+B k:=fun k=>rd_actual_word_mean_span_error n d ε hd hε hε' k S
  have h1:∀ k,rdPoissonMass lam k*F k≤rdPoissonMass lam k*G k+
      (rdPoissonMass lam k*e+rdPoissonMass lam k*B k):=by
    intro k
    have H:=mul_le_mul_of_nonneg_left (show F k≤G k+(e+B k) by have H:=(abs_le.mp (h k)).2;linarith) (rdPoissonMass_nonnegative lam hlam k)
    simpa [mul_add] using H
  have h2:∀ k,rdPoissonMass lam k*G k≤rdPoissonMass lam k*F k+
      (rdPoissonMass lam k*e+rdPoissonMass lam k*B k):=by
    intro k
    have H:=mul_le_mul_of_nonneg_left (show G k≤F k+(e+B k) by have H:=(abs_le.mp (h k)).1;linarith) (rdPoissonMass_nonnegative lam hlam k)
    simpa [mul_add] using H
  have H1:=Summable.tsum_le_tsum h1 sF (sG.add (sE.add sB))
  have H2:=Summable.tsum_le_tsum h2 sG (sF.add (sE.add sB))
  rw [tsum_add sG (sE.add sB),tsum_add sE sB,tsum_mul_right,rdPoissonMass_total lam hlam,one_mul] at H1
  rw [tsum_add sF (sE.add sB),tsum_add sE sB,tsum_mul_right,rdPoissonMass_total lam hlam,one_mul] at H2
  change |(∑' k,rdPoissonMass lam k*F k)-(∑' k,rdPoissonMass lam k*G k)|≤e+(∑' k,rdPoissonMass lam k*B k)
  rw [abs_le]
  constructor <;> linarith

/-- Averaging the actual per-start word-hit probability agrees exactly
with the prior Poisson-count stationary hit probability. -/
theorem rd_stationary_poisson_word_hit_eq (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t)
    (bad:Finset (Fin (n+1))→Prop)[DecidablePred bad]:
    rdExpectation (occDensity d) (rdPoissonWordHit n d t bad)=
      rdPoissonHit n d (rdAttemptTotalRate n d*t) bad:=by
  let lam:=rdAttemptTotalRate n d*t
  have hlam:0≤lam:=mul_nonneg (rdAttemptTotalRate_pos n d hd).le ht
  have HS:∀ S:Finset (Fin (n+1)),Summable (fun k=>rdProductWeight (occDensity d) S*
      (rdPoissonMass lam k*rdHitProbability n d bad k S)):=by
    intro S
    exact (rd_poisson_weighted_bounded_summable lam hlam _ (fun k=>rdHitProbability_bounds n d hd bad k S)).mul_left _
  change (∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*
      (∑' k,rdPoissonMass lam k*rdHitProbability n d bad k S))=
    ∑' k,rdPoissonMass lam k*(∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*rdHitProbability n d bad k S)
  simp_rw [←tsum_mul_left]
  rw [←Summable.tsum_finsetSum (fun S _=>HS S)]
  apply tsum_congr
  intro k
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

#print axioms rd_poisson_weighted_bounded_summable
#print axioms rd_poisson_word_mean_span_error
#print axioms rd_stationary_poisson_word_hit_eq
end RubinsteinDuke
