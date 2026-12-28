import RubinsteinDukeWeightedSpanTransfer
open Finset
namespace RubinsteinDuke

noncomputable def rdPoissonWordValue (n:ℕ)(d t:ℝ)(F:List (RDAttempt n)→ℝ):ℝ:=
    ∑' k:ℕ,rdPoissonMass (rdAttemptTotalRate n d*t) k*rdAttemptWordExpectation n d k F

theorem rd_poisson_word_value_comparison (n:ℕ)(d t e:ℝ)(hd:0≤d)(ht:0≤t)
    (S:Finset (Fin (n+1)))(bad:Finset (Fin (n+1))→Prop)[DecidablePred bad]
    (F G:List (RDAttempt n)→ℝ)(hF:∀ as,0≤F as ∧ F as≤1)(hG:∀ as,0≤G as ∧ G as≤1)
    (h:∀ as,F as≤G as+(e+(if rdWordHit bad S as then 1 else 0))):
    rdPoissonWordValue n d t F≤rdPoissonWordValue n d t G+(e+rdPoissonWordHit n d t bad S):=by
  let lam:=rdAttemptTotalRate n d*t
  have hlam:0≤lam:=mul_nonneg (rdAttemptTotalRate_pos n d hd).le ht
  let f:=fun k=>rdAttemptWordExpectation n d k F
  let g:=fun k=>rdAttemptWordExpectation n d k G
  let b:=fun k=>rdHitProbability n d bad k S
  have hf:∀ k,0≤f k ∧ f k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd k F hF
  have hg:∀ k,0≤g k ∧ g k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd k G hG
  have hb:∀ k,0≤b k ∧ b k≤1:=fun k=>rdHitProbability_bounds n d hd bad k S
  have sf:=rd_poisson_weighted_bounded_summable lam hlam f hf
  have sg:=rd_poisson_weighted_bounded_summable lam hlam g hg
  have sb:=rd_poisson_weighted_bounded_summable lam hlam b hb
  have se:Summable (fun k=>rdPoissonMass lam k*e):=(rdPoissonMass_summable lam).mul_right e
  have H:∀ k,f k≤g k+(e+b k):=by
    intro k
    have H:=rd_attempt_word_expectation_mono n d hd k F _ h
    simp_rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd,
      rd_word_hit_probability_exact n d hd bad k S] at H
    exact H
  have H1:∀ k,rdPoissonMass lam k*f k≤rdPoissonMass lam k*g k+
      (rdPoissonMass lam k*e+rdPoissonMass lam k*b k):=by
    intro k
    simpa [mul_add] using mul_le_mul_of_nonneg_left (H k) (rdPoissonMass_nonnegative lam hlam k)
  have HH:=Summable.tsum_le_tsum H1 sf (sg.add (se.add sb))
  rw [tsum_add sg (se.add sb),tsum_add se sb,tsum_mul_right,rdPoissonMass_total lam hlam,one_mul] at HH
  exact HH

noncomputable def rdPoissonWeightedRangeSurvival (n:ℕ)(d t:ℝ)(S:Finset (Fin (n+1))):ℝ:=
    rdPoissonWordValue n d t (rdWeightedSpanFraction d S (occDensity d*rdLength n))

noncomputable def rdPoissonWeightedSpanThreshold (n:ℕ)(d t K:ℝ)(S:Finset (Fin (n+1))):ℝ:=
    rdPoissonWordValue n d t (rdWeightedSpanThresholdValue d S K)

theorem rd_poisson_weighted_span_fraction_comparison (n:ℕ)(d t ε:ℝ)(hd:0<d)(ht:0≤t)(hε:0<ε)
    (S:Finset (Fin (n+1))):
    |rdPoissonCurrentRangeSurvival n d t S-rdPoissonWeightedRangeSurvival n d t S|≤
      2*ε/occDensity d+rdPoissonWordHit n d t (rdBadConfiguration n d ε) S:=by
  let K:=occDensity d*rdLength n
  have hρ:0<occDensity d:=by unfold occDensity;positivity
  have hK:0<K:=mul_pos hρ (rd_length_pos n)
  let F:=rdCurrentRangeFraction S K
  let G:=rdWeightedSpanFraction d S K
  have hF:=rd_current_range_fraction_bounds S K hK
  have hG:=rd_weighted_span_fraction_bounds d S K hK
  have h:=rd_native_weighted_span_fraction_error n d ε hd hε S
  have H1:=rd_poisson_word_value_comparison n d t (2*ε/occDensity d) hd.le ht S
    (rdBadConfiguration n d ε) F G hF hG (fun as=>by
      have H:=(abs_le.mp (h as)).2;dsimp [F,G,K];linarith)
  have H2:=rd_poisson_word_value_comparison n d t (2*ε/occDensity d) hd.le ht S
    (rdBadConfiguration n d ε) G F hG hF (fun as=>by
      have H:=(abs_le.mp (h as)).1;dsimp [F,G,K];linarith)
  change |rdPoissonWordValue n d t F-rdPoissonWordValue n d t G|≤_
  rw [abs_le];constructor <;> linarith

theorem rd_poisson_weighted_span_threshold_transfer (n:ℕ)(d t ε:ℝ)(hd:0≤d)(ht:0≤t)
    (S:Finset (Fin (n+1)))(K:ℝ):
    rdPoissonSpanThreshold n d t K S≤rdPoissonWeightedSpanThreshold n d t (K+2*ε*rdLength n) S+
      rdPoissonWordHit n d t (rdBadConfiguration n d ε) S ∧
    rdPoissonWeightedSpanThreshold n d t K S≤rdPoissonSpanThreshold n d t (K+2*ε*rdLength n) S+
      rdPoissonWordHit n d t (rdBadConfiguration n d ε) S:=by
  constructor
  · have H:=rd_poisson_word_value_comparison n d t 0 hd ht S (rdBadConfiguration n d ε)
      (rdSpanThresholdValue S K) (rdWeightedSpanThresholdValue d S (K+2*ε*rdLength n))
      (rd_span_threshold_bounds S K) (rd_weighted_span_threshold_bounds d S _)
      (fun as=>by simpa using (rd_native_weighted_span_threshold_transfer n d ε hd S as K).1)
    simpa [rdPoissonSpanThreshold,rdPoissonWeightedSpanThreshold,rdPoissonWordValue] using H
  · have H:=rd_poisson_word_value_comparison n d t 0 hd ht S (rdBadConfiguration n d ε)
      (rdWeightedSpanThresholdValue d S K) (rdSpanThresholdValue S (K+2*ε*rdLength n))
      (rd_weighted_span_threshold_bounds d S K) (rd_span_threshold_bounds S _)
      (fun as=>by simpa using (rd_native_weighted_span_threshold_transfer n d ε hd S as K).2)
    simpa [rdPoissonSpanThreshold,rdPoissonWeightedSpanThreshold,rdPoissonWordValue] using H

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_poisson_word_value_comparison
#print axioms RubinsteinDuke.rd_poisson_weighted_span_fraction_comparison
#print axioms RubinsteinDuke.rd_poisson_weighted_span_threshold_transfer
