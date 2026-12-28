import RubinsteinDukeWeightedSpanAppend
open Finset
namespace RubinsteinDuke

theorem rd_weighted_span_append_monotone {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(xs ys:List (RDAttempt n)):
    rdWeightedSpan d S xs≤rdWeightedSpan d S (xs++ys):=by
  have H:=rd_weighted_extrema_append d S xs ys
  unfold rdWeightedSpan
  rw [H.1,H.2]
  linarith [min_le_left (rdWeightedCurrentExtrema d S xs).1
      (rdWeightedWordTotal d S xs+(rdWeightedCurrentExtrema d (rdNativeOccupationEnd S xs) ys).1),
      le_max_left (rdWeightedCurrentExtrema d S xs).2
      (rdWeightedWordTotal d S xs+(rdWeightedCurrentExtrema d (rdNativeOccupationEnd S xs) ys).2)]

theorem rd_weighted_threshold_append_monotone {n:ℕ}(d K:ℝ)(S:Finset (Fin (n+1)))(xs ys:List (RDAttempt n)):
    rdWeightedSpanThresholdValue d S K (xs++ys)≤rdWeightedSpanThresholdValue d S K xs:=by
  have h:=rd_weighted_span_append_monotone d S xs ys
  unfold rdWeightedSpanThresholdValue
  split_ifs with h1 h2 h2
  · norm_num
  · exact False.elim (h2 (h.trans h1))
  · norm_num
  · norm_num

theorem rd_weighted_threshold_append_shift {n:ℕ}(d η K:ℝ)(S:Finset (Fin (n+1)))(xs ys:List (RDAttempt n)):
    rdWeightedSpanThresholdValue d S K xs≤
      rdWeightedSpanThresholdValue d S (K+2*η*rdLength n) (xs++ys)+
        (if rdCurrentWordHit d η ⟨rdNativeOccupationEnd S xs,0,0⟩ ys then 1 else 0):=by
  by_cases H:rdCurrentWordHit d η ⟨rdNativeOccupationEnd S xs,0,0⟩ ys
  · simp only [H,if_true]
    have H1:=rd_weighted_span_threshold_bounds d S K xs
    have H2:=rd_weighted_span_threshold_bounds d S (K+2*η*rdLength n) (xs++ys)
    linarith [H1.2,H2.1]
  · have HS:=rd_weighted_span_append_small_suffix d η S xs ys H
    simp only [H,if_false,add_zero]
    unfold rdWeightedSpanThresholdValue
    split_ifs with h1 h2 h2
    · norm_num
    · exact False.elim (h2 (by linarith [HS.2]))
    · norm_num
    · norm_num

/-- Integrating a conditional native suffix bound, using a maximal
inequality uniform over the actual occupation at the join. -/
theorem rd_native_suffix_expectation_comparison (n:ℕ)(d η e Q:ℝ)(hd:0≤d)(k l:ℕ)
    (S:Finset (Fin (n+1)))(F G:List (RDAttempt n)→ℝ)
    (hQ:∀ T:Finset (Fin (n+1)),rdNativeCurrentMaxHit n d η T l≤Q)
    (h:∀ xs ys,F (xs++ys)≤G xs+e+
      (if rdCurrentWordHit d η ⟨rdNativeOccupationEnd S xs,0,0⟩ ys then 1 else 0)):
    rdAttemptWordExpectation n d (k+l) F≤rdAttemptWordExpectation n d k G+e+Q:=by
  rw [rd_attempt_word_expectation_append]
  have H:∀ xs:List (RDAttempt n),rdAttemptWordExpectation n d l (fun ys=>F (xs++ys))≤G xs+e+Q:=by
    intro xs
    have HH:=rd_attempt_word_expectation_mono n d hd l _ _ (h xs)
    rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd] at HH
    have hE:rdAttemptWordExpectation n d l
      (fun ys=>if rdCurrentWordHit d η ⟨rdNativeOccupationEnd S xs,0,0⟩ ys then 1 else 0)=
        rdNativeCurrentMaxHit n d η (rdNativeOccupationEnd S xs) l:=
      (rd_current_hit_probability_word_exact n d η hd l _).symm
    rw [hE] at HH
    exact HH.trans (add_le_add_left (hQ _) _)
  have HH:=rd_attempt_word_expectation_mono n d hd k _ _ H
  simp_rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd] at HH
  exact HH

theorem rd_native_prefix_expectation_comparison (n:ℕ)(d η e Q:ℝ)(hd:0≤d)(k l:ℕ)
    (S:Finset (Fin (n+1)))(F G:List (RDAttempt n)→ℝ)
    (hQ:∀ T:Finset (Fin (n+1)),rdNativeCurrentMaxHit n d η T l≤Q)
    (h:∀ xs ys,G xs≤F (xs++ys)+e+
      (if rdCurrentWordHit d η ⟨rdNativeOccupationEnd S xs,0,0⟩ ys then 1 else 0)):
    rdAttemptWordExpectation n d k G≤rdAttemptWordExpectation n d (k+l) F+e+Q:=by
  rw [rd_attempt_word_expectation_append]
  have H:∀ xs:List (RDAttempt n),G xs≤rdAttemptWordExpectation n d l (fun ys=>F (xs++ys))+e+Q:=by
    intro xs
    have HH:=rd_attempt_word_expectation_mono n d hd l (fun _=>G xs) _ (h xs)
    simp_rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd] at HH
    have hE:rdAttemptWordExpectation n d l
      (fun ys=>if rdCurrentWordHit d η ⟨rdNativeOccupationEnd S xs,0,0⟩ ys then 1 else 0)=
        rdNativeCurrentMaxHit n d η (rdNativeOccupationEnd S xs) l:=
      (rd_current_hit_probability_word_exact n d η hd l _).symm
    rw [hE] at HH
    exact HH.trans (add_le_add_left (hQ _) _)
  have HH:=rd_attempt_word_expectation_mono n d hd k _ _ H
  simp_rw [rd_attempt_word_expectation_add,rd_attempt_word_expectation_constant n d hd] at HH
  exact HH

theorem rd_weighted_span_fraction_count_comparison (n:ℕ)(hn:1≤n)(d η τ:ℝ)(hd:0<d)(hη:0<η)(hτ:0≤τ)
    (k l:ℕ)(hl:(l:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ)(S:Finset (Fin (n+1))):
    |rdAttemptWordExpectation n d (k+l) (rdWeightedSpanFraction d S (occDensity d*rdLength n))-
      rdAttemptWordExpectation n d k (rdWeightedSpanFraction d S (occDensity d*rdLength n))|≤
      2*η/occDensity d+64*(1+2*(2*d+1))^2*τ^2/η^4:=by
  let Q:=64*(1+2*(2*d+1))^2*τ^2/η^4
  let e:=2*η/occDensity d
  let F:=rdWeightedSpanFraction d S (occDensity d*rdLength n)
  have hQ:=fun T=>rd_native_current_cubic_max_bound n hn d τ η hd.le hτ hη l hl T
  have H:=rd_native_suffix_expectation_comparison n d η e Q hd.le k l S F F hQ
    (fun xs ys=>by have H:=(abs_le.mp (rd_weighted_span_fraction_append_bound d η hd hη S xs ys)).2
                   dsimp [F,e];linarith)
  have HH:=rd_native_prefix_expectation_comparison n d η e Q hd.le k l S F F hQ
    (fun xs ys=>by have H:=(abs_le.mp (rd_weighted_span_fraction_append_bound d η hd hη S xs ys)).1
                   dsimp [F,e];linarith)
  change |rdAttemptWordExpectation n d (k+l) F-rdAttemptWordExpectation n d k F|≤e+Q
  rw [abs_le];constructor <;> linarith

theorem rd_weighted_span_threshold_count_shift (n:ℕ)(hn:1≤n)(d η τ K:ℝ)(hd:0≤d)(hη:0<η)(hτ:0≤τ)
    (k l:ℕ)(hl:(l:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ)(S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d (k+l) (rdWeightedSpanThresholdValue d S K)≤
      rdAttemptWordExpectation n d k (rdWeightedSpanThresholdValue d S K) ∧
    rdAttemptWordExpectation n d k (rdWeightedSpanThresholdValue d S K)≤
      rdAttemptWordExpectation n d (k+l) (rdWeightedSpanThresholdValue d S (K+2*η*rdLength n))+
        64*(1+2*(2*d+1))^2*τ^2/η^4:=by
  constructor
  · rw [rd_attempt_word_expectation_append]
    apply rd_attempt_word_expectation_mono n d hd
    intro xs
    have H:=rd_attempt_word_expectation_mono n d hd l _ (fun _=>rdWeightedSpanThresholdValue d S K xs)
      (rd_weighted_threshold_append_monotone d K S xs)
    rwa [rd_attempt_word_expectation_constant n d hd] at H
  · have hQ:=fun T=>rd_native_current_cubic_max_bound n hn d τ η hd hτ hη l hl T
    have H:=rd_native_prefix_expectation_comparison n d η 0 _ hd k l S
      (rdWeightedSpanThresholdValue d S (K+2*η*rdLength n)) (rdWeightedSpanThresholdValue d S K) hQ
      (fun xs ys=>by simpa using rd_weighted_threshold_append_shift d η K S xs ys)
    simpa using H

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_weighted_span_append_monotone
#print axioms RubinsteinDuke.rd_native_suffix_expectation_comparison
#print axioms RubinsteinDuke.rd_native_prefix_expectation_comparison
#print axioms RubinsteinDuke.rd_weighted_span_fraction_count_comparison
#print axioms RubinsteinDuke.rd_weighted_span_threshold_count_shift
