import RubinsteinDukeWorstWindow
open Finset
namespace RubinsteinDuke

noncomputable def rdSpanThresholdValue {n:ℕ}(S:Finset (Fin (n+1)))(K:ℝ)(as:List (RDAttempt n)):ℝ:=
  if ((rdLeftCurrentExtrema S as).2:ℝ)-((rdLeftCurrentExtrema S as).1:ℝ)≤K then 1 else 0

noncomputable def rdPoissonSpanThreshold (n:ℕ)(d t K:ℝ)(S:Finset (Fin (n+1))):ℝ:=
  ∑' k:ℕ,rdPoissonMass (rdAttemptTotalRate n d*t) k*
    rdAttemptWordExpectation n d k (rdSpanThresholdValue S K)

theorem rd_span_threshold_bounds {n:ℕ}(S:Finset (Fin (n+1)))(K:ℝ)(as:List (RDAttempt n)):
    0≤rdSpanThresholdValue S K as ∧ rdSpanThresholdValue S K as≤1:=by
  unfold rdSpanThresholdValue
  split_ifs <;> norm_num

/-- On a good actual word, existence of any surviving rank implies the
actual left-current span is no larger than the enlarged mean occupancy. -/
theorem rd_feasible_window_implies_span {n:ℕ}(S:Finset (Fin (n+1)))(K E:ℝ)
    (as:List (RDAttempt n))(h:rdOccupationWordBand S K E as)
    (hfeas:(rdRankWindow S as).1≤(rdRankWindow S as).2):
    ((rdLeftCurrentExtrema S as).2:ℝ)-((rdLeftCurrentExtrema S as).1:ℝ)≤K+E:=by
  have hlow:=rd_rank_window_lower_current_min S as
  have hhi:|((rdRankWindow S as).2:ℝ)-(K-((rdLeftCurrentExtrema S as).2:ℝ))|≤E:=
    rd_rank_window_upper_current_max S K E as h
  have HF:((rdRankWindow S as).1:ℝ)≤((rdRankWindow S as).2:ℝ):=by exact_mod_cast hfeas
  have HL:((rdRankWindow S as).1:ℝ)=1-((rdLeftCurrentExtrema S as).1:ℝ):=by exact_mod_cast hlow
  linarith [(abs_le.mp hhi).2]

theorem rd_window_feasible_le_span_plus_hit (n:ℕ)(d ε:ℝ)(hε:0≤ε)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    rdWindowFeasibleValue S as≤
      rdSpanThresholdValue S ((occDensity d+ε)*rdLength n) as+
      (if rdWordHit (rdBadConfiguration n d ε) S as then 1 else 0):=by
  by_cases hh:rdWordHit (rdBadConfiguration n d ε) S as
  · have H:=rd_window_feasible_bounds S as
    have G:=rd_span_threshold_bounds S ((occDensity d+ε)*rdLength n) as
    simp only [hh,if_true]
    linarith [H.2,G.1]
  · simp only [hh,if_false,add_zero]
    by_cases hfeas:(rdRankWindow S as).1≤(rdRankWindow S as).2
    · have H:=rd_feasible_window_implies_span S _ _ as (rd_word_not_bad_occupation_band n d ε hε S as hh) hfeas
      have H':((rdLeftCurrentExtrema S as).2:ℝ)-((rdLeftCurrentExtrema S as).1:ℝ)≤
        (occDensity d+ε)*rdLength n:=by linarith
      simp [rdWindowFeasibleValue,rdSpanThresholdValue,hfeas,H']
    · simp only [rdWindowFeasibleValue,hfeas,if_false]
      exact (rd_span_threshold_bounds S _ as).1

theorem rd_poisson_feasible_le_span_plus_hit (n:ℕ)(d t ε:ℝ)(hd:0≤d)(ht:0≤t)(hε:0≤ε)
    (S:Finset (Fin (n+1))):
    rdPoissonWindowFeasible n d t S≤
      rdPoissonSpanThreshold n d t ((occDensity d+ε)*rdLength n) S+
      rdPoissonWordHit n d t (rdBadConfiguration n d ε) S:=by
  let lam:=rdAttemptTotalRate n d*t
  have hlam:0≤lam:=mul_nonneg (rdAttemptTotalRate_pos n d hd).le ht
  let F:=fun k=>rdAttemptWordExpectation n d k (rdWindowFeasibleValue S)
  let G:=fun k=>rdAttemptWordExpectation n d k (rdSpanThresholdValue S ((occDensity d+ε)*rdLength n))
  let B:=fun k=>rdHitProbability n d (rdBadConfiguration n d ε) k S
  have hF:∀ k,0≤F k ∧ F k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd k _ (rd_window_feasible_bounds S)
  have hG:∀ k,0≤G k ∧ G k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd k _ (rd_span_threshold_bounds S _)
  have hB:∀ k,0≤B k ∧ B k≤1:=fun k=>rdHitProbability_bounds n d hd _ k S
  have sF:=rd_poisson_weighted_bounded_summable lam hlam F hF
  have sG:=rd_poisson_weighted_bounded_summable lam hlam G hG
  have sB:=rd_poisson_weighted_bounded_summable lam hlam B hB
  have h:∀ k,F k≤G k+B k:=by
    intro k
    have H:=rd_attempt_word_expectation_mono n d hd k (rdWindowFeasibleValue S) _
      (rd_window_feasible_le_span_plus_hit n d ε hε S)
    rw [rd_attempt_word_expectation_add,rd_word_hit_probability_exact n d hd] at H
    exact H
  have H:=Summable.tsum_le_tsum (fun k=>by
    rw [←mul_add];exact mul_le_mul_of_nonneg_left (h k) (rdPoissonMass_nonnegative lam hlam k)) sF (sG.add sB)
  rw [Summable.tsum_add sG sB] at H
  exact H

/-- Uniform actual worst-start survival after the proven concrete burn-in
is bounded by the stationary Poisson-word current-span threshold event,
the actual stationary concentration error, and uniform occupancy TV. -/
theorem rd_worst_start_after_burn_span (n:ℕ)(d t ε:ℝ)(hd:0<d)(ht:0≤t)(hε:0≤ε)(p:RDOneMark n):
    rdOneMarkSurvival n d (rdOccupancyBurnIn n+t) p≤
      rdExpectation (occDensity d) (rdPoissonSpanThreshold n d t ((occDensity d+ε)*rdLength n))+
      rdPoissonHit n d (rdAttemptTotalRate n d*t) (rdBadConfiguration n d ε)+2/((n:ℝ)+2):=by
  let ρ:=occDensity d
  have hρ:=rdOccDensity_interval d hd.le
  have H:=rd_worst_start_after_burn_window n d t hd ht p
  have H' := rdExpectation_mono ρ hρ.1 hρ.2 (rdPoissonWindowFeasible n d t)
    (rdPoissonSpanThreshold n d t ((ρ+ε)*rdLength n)+rdPoissonWordHit n d t (rdBadConfiguration n d ε))
    (rd_poisson_feasible_le_span_plus_hit n d t ε hd.le ht hε)
  rw [map_add,rd_stationary_poisson_word_hit_eq n d t hd.le ht] at H'
  exact H.trans (add_le_add_right H' _)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_feasible_window_implies_span
#print axioms RubinsteinDuke.rd_window_feasible_le_span_plus_hit
#print axioms RubinsteinDuke.rd_poisson_feasible_le_span_plus_hit
#print axioms RubinsteinDuke.rd_worst_start_after_burn_span
