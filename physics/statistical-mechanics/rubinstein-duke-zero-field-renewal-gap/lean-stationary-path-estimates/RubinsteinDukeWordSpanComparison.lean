import RubinsteinDukeWordHitLaw

open Finset
namespace RubinsteinDuke

theorem rd_rank_window_fraction_bounds {n:ℕ}(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    0≤rdRankWindowFraction S as ∧ rdRankWindowFraction S as≤1:=by
  unfold rdRankWindowFraction
  constructor
  · positivity
  · by_cases h:S.card=0
    · simp [h]
    · apply (div_le_one₀ (by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
      exact_mod_cast rd_rank_window_count_le_initial S as

theorem rd_actual_word_span_error (n:ℕ)(d ε:ℝ)(hd:0<d)(hε:0<ε)(hε':ε<occDensity d)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    |rdRankWindowFraction S as-rdCurrentRangeFraction S (occDensity d*rdLength n) as|≤
      2*ε/occDensity d+(if rdWordHit (rdBadConfiguration n d ε) S as then 1 else 0):=by
  have hρ:0<occDensity d:=lt_trans hε hε'
  have hN:=rd_length_pos n
  have hK:0<occDensity d*rdLength n:=mul_pos hρ hN
  by_cases h:rdWordHit (rdBadConfiguration n d ε) S as
  · have hF:=rd_rank_window_fraction_bounds S as
    have hG:=rd_current_range_fraction_bounds S _ hK as
    have hh:|rdRankWindowFraction S as-rdCurrentRangeFraction S (occDensity d*rdLength n) as|≤1:=by
      rw [abs_le];constructor <;> linarith [hF.1,hF.2,hG.1,hG.2]
    simp only [h,if_true]
    have H:0≤2*ε/occDensity d:=by positivity
    exact hh.trans (by linarith)
  · have H:=rd_word_not_bad_occupation_band n d ε hε.le S as h
    have HH:=rd_actual_rank_fraction_current_range_error S _ _ hK (mul_lt_mul_of_pos_right hε' hN) as H
    simp only [h,if_false,add_zero]
    convert HH using 1
    field_simp [hρ.ne',hN.ne']

/-- Actual finite word-law comparison. No independence of successive
occupations is imposed: the entire failure event is the native hit recursion. -/
theorem rd_actual_word_mean_span_error (n:ℕ)(d ε:ℝ)(hd:0<d)(hε:0<ε)(hε':ε<occDensity d)
    (k:ℕ)(S:Finset (Fin (n+1))):
    |rdAttemptWordExpectation n d k (rdRankWindowFraction S)-
      rdAttemptWordExpectation n d k (rdCurrentRangeFraction S (occDensity d*rdLength n))|≤
      2*ε/occDensity d+rdHitProbability n d (rdBadConfiguration n d ε) k S:=by
  let F:=rdRankWindowFraction S
  let G:=rdCurrentRangeFraction S (occDensity d*rdLength n)
  let B:=fun as:List (RDAttempt n)=>if rdWordHit (rdBadConfiguration n d ε) S as then (1:ℝ) else 0
  let e:=2*ε/occDensity d
  have H:∀ as,|F as-G as|≤e+B as:=rd_actual_word_span_error n d ε hd hε hε' S
  have HF:∀ as,F as≤G as+(e+B as):=by intro as;have h:=(abs_le.mp (H as)).2;linarith
  have HG:∀ as,G as≤F as+(e+B as):=by intro as;have h:=(abs_le.mp (H as)).1;linarith
  have h1:=rd_attempt_word_expectation_mono n d hd.le k F _ HF
  have h2:=rd_attempt_word_expectation_mono n d hd.le k G _ HG
  simp_rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd.le] at h1 h2
  have HB:rdAttemptWordExpectation n d k B=rdHitProbability n d (rdBadConfiguration n d ε) k S:=
    rd_word_hit_probability_exact n d hd.le _ k S
  rw [HB] at h1 h2
  change |rdAttemptWordExpectation n d k F-rdAttemptWordExpectation n d k G|≤e+_
  rw [abs_le]
  constructor <;> linarith

#print axioms rd_rank_window_fraction_bounds
#print axioms rd_actual_word_span_error
#print axioms rd_actual_word_mean_span_error
end RubinsteinDuke
