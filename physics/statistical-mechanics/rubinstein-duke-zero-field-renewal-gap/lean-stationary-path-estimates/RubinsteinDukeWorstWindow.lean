import RubinsteinDukeKilledOccupancyDomination
open Finset
namespace RubinsteinDuke

noncomputable def rdWindowFeasibleValue {n:ℕ}(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):ℝ:=
  if (rdRankWindow S as).1≤(rdRankWindow S as).2 then 1 else 0

noncomputable def rdPoissonWindowFeasible (n:ℕ)(d t:ℝ)(S:Finset (Fin (n+1))):ℝ:=
  ∑' k:ℕ,rdPoissonMass (rdAttemptTotalRate n d*t) k*
    rdAttemptWordExpectation n d k (rdWindowFeasibleValue S)

theorem rd_window_feasible_bounds {n:ℕ}(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    0≤rdWindowFeasibleValue S as ∧ rdWindowFeasibleValue S as≤1:=by
  unfold rdWindowFeasibleValue
  split_ifs <;> norm_num

theorem rd_poisson_window_feasible_bounds (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t)(S:Finset (Fin (n+1))):
    0≤rdPoissonWindowFeasible n d t S ∧ rdPoissonWindowFeasible n d t S≤1:=by
  let lam:=rdAttemptTotalRate n d*t
  have hlam:0≤lam:=mul_nonneg (rdAttemptTotalRate_pos n d hd).le ht
  let F:=fun k=>rdAttemptWordExpectation n d k (rdWindowFeasibleValue S)
  have hF:∀ k,0≤F k ∧ F k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd k _ (rd_window_feasible_bounds S)
  change 0≤(∑' k,rdPoissonMass lam k*F k) ∧ (∑' k,rdPoissonMass lam k*F k)≤1
  constructor
  · exact tsum_nonneg (fun k=>mul_nonneg (rdPoissonMass_nonnegative lam hlam k) (hF k).1)
  · calc
      _≤∑' k,rdPoissonMass lam k:=Summable.tsum_le_tsum
        (fun k=>mul_le_of_le_one_right (rdPoissonMass_nonnegative lam hlam k) (hF k).2)
        (rd_poisson_weighted_bounded_summable lam hlam F hF) (rdPoissonMass_summable lam)
      _=1:=rdPoissonMass_total lam hlam

/-- Surviving any specified initial mark requires a feasible initial rank
interval. This bounds every actual marked start by one occupation test. -/
theorem rd_one_mark_survival_le_window_feasible (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t)(p:RDOneMark n):
    rdOneMarkSurvival n d t p≤rdPoissonWindowFeasible n d t p.val.1:=by
  obtain ⟨⟨S,r⟩,hr⟩:∃ x:RDOccMarkPair n,rdOccMarkToOne n x=p:=(rdOccMarkEquiv n).surjective p
  subst p
  let lam:=rdAttemptTotalRate n d*t
  have hlam:0≤lam:=mul_nonneg (rdAttemptTotalRate_pos n d hd).le ht
  let F:=fun k=>rdAttemptWordExpectation n d k (rdWindowFeasibleValue S)
  have hF:∀ k,0≤F k ∧ F k≤1:=fun k=>rd_attempt_word_expectation_bounds n d hd k _ (rd_window_feasible_bounds S)
  change (∑' k,rdPoissonMass lam k*rdKilledIter n d k (fun _=>1) (rdOccMarkToOne n ⟨S,r⟩))≤∑' k,rdPoissonMass lam k*F k
  apply Summable.tsum_le_tsum _ (rd_killed_poisson_summable n d t hd ht _ _) (rd_poisson_weighted_bounded_summable lam hlam F hF)
  intro k
  apply mul_le_mul_of_nonneg_left _ (rdPoissonMass_nonnegative lam hlam k)
  rw [rd_actual_killed_iter_rank_window n d hd k S r.val r.property]
  apply rd_attempt_word_expectation_mono n d hd k
  intro as
  unfold rdWindowFeasibleValue
  split_ifs with h h'
  · norm_num
  · exfalso
    exact h' (h.1.trans h.2)
  · norm_num
  · norm_num

/-- Actual arbitrary marked start after concrete occupancy burn-in is
bounded by the stationary product expectation of the feasible-window
event plus the proven uniform TV error. No assumption of a uniform rank. -/
theorem rd_worst_start_after_burn_window (n:ℕ)(d t:ℝ)(hd:0<d)(ht:0≤t)(p:RDOneMark n):
    rdOneMarkSurvival n d (rdOccupancyBurnIn n+t) p≤
      rdExpectation (occDensity d) (rdPoissonWindowFeasible n d t)+2/((n:ℝ)+2):=by
  have hb:0≤rdOccupancyBurnIn n:=by
    unfold rdOccupancyBurnIn
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [show 0≤(n:ℝ) by positivity]))
  have H:=rd_killed_poisson_semigroup n d (rdOccupancyBurnIn n) t hd hb ht (fun _=>1)
  change rdKilledPoisson n d (rdOccupancyBurnIn n+t) (fun _=>1)=
    rdKilledPoisson n d (rdOccupancyBurnIn n) (rdOneMarkSurvival n d t) at H
  unfold rdOneMarkSurvival
  rw [H]
  have hF:=rd_poisson_window_feasible_bounds n d t hd.le ht
  have hDom:=rd_killed_poisson_occ_domination n d (rdOccupancyBurnIn n) hd.le hb
    (rdOneMarkSurvival n d t) (rdPoissonWindowFeasible n d t) hF
    (rd_one_mark_survival_le_window_feasible n d t hd.le ht) p
  have hMix:=rdActual_occupancy_burn_in n d hd.le (rdPoissonWindowFeasible n d t) hF p.val.1
  exact hDom.trans (by linarith [(abs_le.mp hMix).2])

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_poisson_window_feasible_bounds
#print axioms RubinsteinDuke.rd_one_mark_survival_le_window_feasible
#print axioms RubinsteinDuke.rd_worst_start_after_burn_window
