import RubinsteinDukeRankWindowCount
open Finset
open scoped BigOperators
namespace RubinsteinDuke

theorem rd_attempt_word_expectation_fin_sum {ι:Type*}(n:ℕ)(d:ℝ)(k:ℕ)
    (s:Finset ι)(F:ι→List (RDAttempt n)→ℝ):
    rdAttemptWordExpectation n d k (fun as=>∑ i∈s,F i as)=
      ∑ i∈s,rdAttemptWordExpectation n d k (F i):=by
  induction k generalizing F with
  | zero=>rfl
  | succ k ih=>
    simp only [rdAttemptWordExpectation]
    simp_rw [ih,Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_div]

theorem rd_attempt_word_expectation_div (n:ℕ)(d:ℝ)(k:ℕ)
    (F:List (RDAttempt n)→ℝ)(c:ℝ):
    rdAttemptWordExpectation n d k (fun as=>F as/c)=rdAttemptWordExpectation n d k F/c:=by
  induction k generalizing F with
  | zero=>rfl
  | succ k ih=>
    simp only [rdAttemptWordExpectation]
    simp_rw [ih,←mul_div_assoc,←Finset.sum_div]
    exact div_right_comm _ _ _

noncomputable def rdRankWindowFraction {n:ℕ}(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):ℝ:=
    (((rdRankWindow S as).2+1-(rdRankWindow S as).1).toNat:ℝ)/(S.card:ℝ)

theorem rd_actual_uniform_rank_iter_window (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)(S:Finset (Fin (n+1))):
    rdUniformMarkAverage n (rdKilledIter n d k (fun _=>1)) S=
      rdAttemptWordExpectation n d k (rdRankWindowFraction S):=by
  unfold rdUniformMarkAverage
  have H:∀ r:{r//r∈S},
    rdKilledIter n d k (fun _=>1) (rdOccMarkEquiv n ⟨S,r⟩)=
      rdAttemptWordExpectation n d k (fun as=>if rdAttemptWordMark S (some r.val) as=none then 0 else 1):=
    fun r=>rd_actual_killed_iter_word_law n d hd k S r.val r.property
  simp_rw [H]
  rw [←rd_attempt_word_expectation_fin_sum,←rd_attempt_word_expectation_div]
  apply rd_attempt_word_expectation_congr
  intro as
  exact rd_actual_uniform_rank_word_survival n S as

noncomputable def rdPoissonWindowSurvival (n:ℕ)(d t:ℝ)(S:Finset (Fin (n+1))):ℝ:=
    ∑' k:ℕ,rdPoissonMass (((n:ℝ)+2*(2*d+1))*t) k*
      rdAttemptWordExpectation n d k (rdRankWindowFraction S)

theorem rd_actual_uniform_rank_poisson_window (n:ℕ)(d t:ℝ)(hd:0≤d)(ht:0≤t)
    (S:Finset (Fin (n+1))):
    rdUniformMarkAverage n (rdOneMarkSurvival n d t) S=rdPoissonWindowSurvival n d t S:=by
  unfold rdPoissonWindowSurvival
  simp_rw [←rd_actual_uniform_rank_iter_window n d hd]
  unfold rdUniformMarkAverage rdOneMarkSurvival rdKilledPoisson
  have H:∀ i:{r//r∈S},Summable (fun k:ℕ=>rdPoissonMass (((n:ℝ)+2*(2*d+1))*t) k*
       rdKilledIter n d k (fun _=>1) (rdOccMarkEquiv n ⟨S,i⟩)):=
    fun i=>rd_killed_poisson_summable n d t hd ht _ _
  rw [←tsum_finsetSum (fun i _=>H i),←tsum_div_const]
  apply tsum_congr
  intro k
  rw [←Finset.mul_sum,mul_div_assoc]

/-- The actual equilibrium killed survival is within the explicit size-bias
TV cost of the product-start expectation of the exact native rank-window fraction. -/
theorem rd_actual_mean_survival_poisson_window_tv (n:ℕ)(d t:ℝ)(hd:0<d)(ht:0≤t):
    |rdOneMarkMeanSurvival n d t-rdExpectation (occDensity d) (rdPoissonWindowSurvival n d t)|≤
      Real.sqrt (rdLength n*occDensity d*(1-occDensity d))/(2*occDensity d*rdLength n):=by
  have H:=rd_one_mark_mean_survival_product_start_tv n d t hd ht
  rw [show rdUniformMarkAverage n (rdOneMarkSurvival n d t)=rdPoissonWindowSurvival n d t by funext S;exact rd_actual_uniform_rank_poisson_window n d t hd.le ht S] at H
  exact H

#print axioms rd_attempt_word_expectation_fin_sum
#print axioms rd_attempt_word_expectation_div
#print axioms rd_actual_uniform_rank_iter_window
#print axioms rd_actual_uniform_rank_poisson_window
#print axioms rd_actual_mean_survival_poisson_window_tv
end RubinsteinDuke
