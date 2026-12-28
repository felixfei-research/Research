import RubinsteinDukeClockSpanCount
open Finset
namespace RubinsteinDuke

theorem rd_poisson_count_comparison_upper (lam c e g:ℝ)(hlam:0≤lam)(hc:0<c)(he:0≤e)
    (F:ℕ→ℝ)(hF:∀ k,0≤F k ∧ F k≤1)(hg:0≤g)
    (h:∀ k:ℕ,|(k:ℝ)-lam|≤c→F k≤g+e):
    (∑' k,rdPoissonMass lam k*F k)≤g+e+lam/c^2:=by
  let B:=fun k:ℕ=>if c < |(k:ℝ)-lam| then (1:ℝ) else 0
  have hB:∀ k,0≤B k ∧ B k≤1:=by intro k;unfold B;split_ifs <;> norm_num
  have sf:=rd_poisson_weighted_bounded_summable lam hlam F hF
  have sb:=rd_poisson_weighted_bounded_summable lam hlam B hB
  have se:Summable (fun k=>rdPoissonMass lam k*(g+e)):=(rdPoissonMass_summable lam).mul_right _
  have H:∀ k,F k≤g+e+B k:=by
    intro k
    by_cases hb:c < |(k:ℝ)-lam|
    · simp only [B,hb,if_true];linarith [(hF k).2]
    · simp only [B,hb,if_false,add_zero];exact h k (le_of_not_gt hb)
  have HH:=Summable.tsum_le_tsum
    (fun k=>by simpa [mul_add] using mul_le_mul_of_nonneg_left (H k) (rdPoissonMass_nonnegative lam hlam k))
    sf (se.add sb)
  rw [Summable.tsum_add se sb,tsum_mul_right,rdPoissonMass_total lam hlam,one_mul] at HH
  exact HH.trans (add_le_add_left (rd_poisson_count_chebyshev lam c hlam hc) _)

theorem rd_poisson_count_comparison_lower (lam c e g:ℝ)(hlam:0≤lam)(hc:0<c)(he:0≤e)
    (F:ℕ→ℝ)(hF:∀ k,0≤F k ∧ F k≤1)(hg:g≤1)
    (h:∀ k:ℕ,|(k:ℝ)-lam|≤c→g≤F k+e):
    g≤(∑' k,rdPoissonMass lam k*F k)+e+lam/c^2:=by
  let B:=fun k:ℕ=>if c < |(k:ℝ)-lam| then (1:ℝ) else 0
  have hB:∀ k,0≤B k ∧ B k≤1:=by intro k;unfold B;split_ifs <;> norm_num
  have sf:=rd_poisson_weighted_bounded_summable lam hlam F hF
  have sb:=rd_poisson_weighted_bounded_summable lam hlam B hB
  have se:Summable (fun k=>rdPoissonMass lam k*e):=(rdPoissonMass_summable lam).mul_right _
  have sg:Summable (fun k=>rdPoissonMass lam k*g):=(rdPoissonMass_summable lam).mul_right _
  have H:∀ k,g≤F k+e+B k:=by
    intro k
    by_cases hb:c < |(k:ℝ)-lam|
    · simp only [B,hb,if_true];linarith [(hF k).1]
    · simp only [B,hb,if_false,add_zero];exact h k (le_of_not_gt hb)
  have HH:=Summable.tsum_le_tsum
    (fun k=>by simpa [mul_add] using mul_le_mul_of_nonneg_left (H k) (rdPoissonMass_nonnegative lam hlam k))
    sg ((sf.add se).add sb)
  rw [Summable.tsum_add (sf.add se) sb,Summable.tsum_add sf se,tsum_mul_right,tsum_mul_right,
    rdPoissonMass_total lam hlam,one_mul,one_mul] at HH
  exact HH.trans (add_le_add_left (rd_poisson_count_chebyshev lam c hlam hc) _)

noncomputable def rdDeterministicWeightedRangeSurvival (n:ℕ)(d T:ℝ)(S:Finset (Fin (n+1))):ℝ:=
    rdAttemptWordExpectation n d (rdCubicClockAttemptCount n d T)
      (rdWeightedSpanFraction d S (occDensity d*rdLength n))

noncomputable def rdDeterministicWeightedSpanThreshold (n:ℕ)(d T K:ℝ)(S:Finset (Fin (n+1))):ℝ:=
    rdAttemptWordExpectation n d (rdCubicClockAttemptCount n d T) (rdWeightedSpanThresholdValue d S K)

/-- Actual Poisson count vs explicit deterministic floor at the same
cubic physical horizon. The comparison uses the true native suffix
maximum at arbitrary initial occupation, not a stochastic time-change
assumption. -/
theorem rd_poisson_deterministic_weighted_range_bound (n:ℕ)(hn:1≤n)(d T δ η:ℝ)
    (hd:0<d)(hT:0≤T)(hδ:0<δ)(hη:0<η)
    (hAδ:1≤rdAttemptTotalRate n d*(rdLength n)^3*δ)
    (S:Finset (Fin (n+1))):
    |rdPoissonWeightedRangeSurvival n d ((rdLength n)^3*T) S-
      rdDeterministicWeightedRangeSurvival n d T S|≤
      2*η/occDensity d+64*(1+2*(2*d+1))^2*(2*δ)^2/η^4+
      T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2):=by
  let A:=rdAttemptTotalRate n d*(rdLength n)^3
  let lam:=A*T
  let m:=rdCubicClockAttemptCount n d T
  let F:=fun k=>rdAttemptWordExpectation n d k (rdWeightedSpanFraction d S (occDensity d*rdLength n))
  let e:=2*η/occDensity d+64*(1+2*(2*d+1))^2*(2*δ)^2/η^4
  have hA:0<A:=mul_pos (rdAttemptTotalRate_pos n d hd.le) (pow_pos (rd_length_pos n) _)
  have hlam:0≤lam:=mul_nonneg hA.le hT
  have hc:0<A*δ:=mul_pos hA hδ
  have hρ:0<occDensity d:=by unfold occDensity;positivity
  have hK:0<occDensity d*rdLength n:=mul_pos hρ (rd_length_pos n)
  have hF:∀ k,0≤F k ∧ F k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd.le k _
    (rd_weighted_span_fraction_bounds d S _ hK)
  have he:0≤e:=by unfold e;positivity
  have H:∀ k:ℕ,|(k:ℝ)-lam|≤A*δ→|F k-F m|≤e:=by
    intro k hk
    exact rd_weighted_span_fraction_arbitrary_counts n hn d η (2*δ) hd hη (by positivity) k m
      (rd_poisson_count_close_to_floor n d T δ hd.le hT hδ hAδ k hk) S
  have Hu:=rd_poisson_count_comparison_upper lam (A*δ) e (F m) hlam hc he F hF (hF m).1
    (fun k hk=>by have H:=(abs_le.mp (H k hk)).2;linarith)
  have Hl:=rd_poisson_count_comparison_lower lam (A*δ) e (F m) hlam hc he F hF (hF m).2
    (fun k hk=>by have H:=(abs_le.mp (H k hk)).1;linarith)
  have HR:lam/(A*δ)^2=T/(A*δ^2):=by unfold lam;field_simp [hA.ne',hδ.ne']
  rw [HR] at Hu Hl
  unfold rdPoissonWeightedRangeSurvival rdPoissonWordValue rdDeterministicWeightedRangeSurvival
  rw [←mul_assoc]
  change |(∑' k,rdPoissonMass lam k*F k)-F m|≤e+T/(A*δ^2)
  rw [abs_le]
  constructor <;> linarith

theorem rd_poisson_deterministic_weighted_threshold_bound (n:ℕ)(hn:1≤n)(d T δ η K:ℝ)
    (hd:0≤d)(hT:0≤T)(hδ:0<δ)(hη:0<η)
    (hAδ:1≤rdAttemptTotalRate n d*(rdLength n)^3*δ)
    (S:Finset (Fin (n+1))):
    rdPoissonWeightedSpanThreshold n d ((rdLength n)^3*T) K S≤
      rdDeterministicWeightedSpanThreshold n d T (K+2*η*rdLength n) S+
      64*(1+2*(2*d+1))^2*(2*δ)^2/η^4+T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2) ∧
    rdDeterministicWeightedSpanThreshold n d T K S≤
      rdPoissonWeightedSpanThreshold n d ((rdLength n)^3*T) (K+2*η*rdLength n) S+
      64*(1+2*(2*d+1))^2*(2*δ)^2/η^4+T/(rdAttemptTotalRate n d*(rdLength n)^3*δ^2):=by
  let A:=rdAttemptTotalRate n d*(rdLength n)^3
  let lam:=A*T
  let m:=rdCubicClockAttemptCount n d T
  let F:=fun k=>rdAttemptWordExpectation n d k (rdWeightedSpanThresholdValue d S K)
  let G:=fun k=>rdAttemptWordExpectation n d k (rdWeightedSpanThresholdValue d S (K+2*η*rdLength n))
  let e:=64*(1+2*(2*d+1))^2*(2*δ)^2/η^4
  have hA:0<A:=mul_pos (rdAttemptTotalRate_pos n d hd) (pow_pos (rd_length_pos n) _)
  have hlam:0≤lam:=mul_nonneg hA.le hT
  have hc:0<A*δ:=mul_pos hA hδ
  have hF:∀ k,0≤F k ∧ F k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd k _
    (rd_weighted_span_threshold_bounds d S K)
  have hG:∀ k,0≤G k ∧ G k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd k _
    (rd_weighted_span_threshold_bounds d S _)
  have he:0≤e:=by unfold e;positivity
  have H:∀ k:ℕ,|(k:ℝ)-lam|≤A*δ→F k≤G m+e ∧ F m≤G k+e:=by
    intro k hk
    exact rd_weighted_span_threshold_arbitrary_counts n hn d η (2*δ) K hd hη (by positivity) k m
      (rd_poisson_count_close_to_floor n d T δ hd hT hδ hAδ k hk) S
  have Hu:=rd_poisson_count_comparison_upper lam (A*δ) e (G m) hlam hc he F hF (hG m).1
    (fun k hk=>(H k hk).1)
  have Hl:=rd_poisson_count_comparison_lower lam (A*δ) e (F m) hlam hc he G hG (hF m).2
    (fun k hk=>(H k hk).2)
  have HR:lam/(A*δ)^2=T/(A*δ^2):=by unfold lam;field_simp [hA.ne',hδ.ne']
  rw [HR] at Hu Hl
  unfold rdPoissonWeightedSpanThreshold rdPoissonWordValue rdDeterministicWeightedSpanThreshold
  rw [←mul_assoc]
  exact ⟨Hu,Hl⟩

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_poisson_deterministic_weighted_range_bound
#print axioms RubinsteinDuke.rd_poisson_deterministic_weighted_threshold_bound
