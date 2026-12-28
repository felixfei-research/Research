import RubinsteinDukeConditionalWeightedCubic
open Finset
namespace RubinsteinDuke

noncomputable def rdWeightedWordTotal {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1))):
    List (RDAttempt n)→ℝ
 | []=>0
 | a::as=>rdAttemptCurrentIncrement d S a+rdWeightedWordTotal d (rdAttemptNext S a) as

noncomputable def rdAugmentedWordEnd {n:ℕ}(d:ℝ)(X:RDCurrentState n):
    List (RDAttempt n)→RDCurrentState n
 | []=>X
 | a::as=>rdAugmentedWordEnd d (rdAttemptCurrentNext d X a) as

theorem rd_augmented_word_current {n:ℕ}(d:ℝ)(X:RDCurrentState n)(as:List (RDAttempt n)):
    (rdAugmentedWordEnd d X as).current=X.current+rdWeightedWordTotal d X.occupation as:=by
  induction as generalizing X with
  | nil=>simp [rdAugmentedWordEnd,rdWeightedWordTotal]
  | cons a as ih=>
    simp only [rdAugmentedWordEnd,ih,rdAttemptCurrentNext,rdWeightedWordTotal]
    ring

theorem rd_current_iter_exact_word (n:ℕ)(d:ℝ)(k:ℕ)(F:RDCurrentState n→ℝ)(X:RDCurrentState n):
    rdCurrentIter n d k F X=rdAttemptWordExpectation n d k (fun as=>F (rdAugmentedWordEnd d X as)):=by
  induction k generalizing X with
  | zero=>rfl
  | succ k ih=>
    simp only [rdCurrentIter,rdAttemptWordExpectation,rdAugmentedWordEnd]
    change (∑ a:RDAttempt n,rdAttemptProbability d a*rdCurrentIter n d k F (rdAttemptCurrentNext d X a))=_
    simp_rw [ih,rdAttemptProbability,div_mul_eq_mul_div,← Finset.sum_div]
    rfl

noncomputable def rdOccupationCompensation (n:ℕ)(d:ℝ):ℕ→Finset (Fin (n+1))→ℝ
 | 0=>fun _=>0
 | k+1=>fun S=>rdBracketDensity n d S/rdAttemptTotalRate n d+
    rdAttemptKernel n d (rdOccupationCompensation n d k) S

theorem rd_current_iter_compensator (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)(X:RDCurrentState n):
    rdCurrentIter n d k (fun Y=>Y.quadraticCompensator) X=
      X.quadraticCompensator+rdOccupationCompensation n d k X.occupation:=by
  induction k generalizing X with
  | zero=>simp [rdCurrentIter,rdOccupationCompensation]
  | succ k ih=>
    simp only [rdCurrentIter,rdOccupationCompensation]
    change (∑ a:RDAttempt n,rdAttemptProbability d a*
      rdCurrentIter n d k (fun Y=>Y.quadraticCompensator) (rdAttemptCurrentNext d X a))=_
    simp_rw [ih,rdAttemptCurrentNext,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,rdAttemptProbability_sum n d hd,one_mul]
    change _ = X.quadraticCompensator+(rdBracketDensity n d X.occupation / rdAttemptTotalRate n d + ∑ x:RDAttempt n,rdAttemptProbability d x*rdOccupationCompensation n d k (rdAttemptNext X.occupation x))
    ring

theorem rd_stationary_compensator_mean (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ):
    rdExpectation (occDensity d) (rdOccupationCompensation n d k)=
      (k:ℝ)*rdExpectation (occDensity d) (rdBracketDensity n d)/rdAttemptTotalRate n d:=by
  induction k with
  | zero=>simp [rdOccupationCompensation,show (fun _:Finset (Fin (n+1))=>(0:ℝ))=0 by rfl]
  | succ k ih=>
    have h:rdOccupationCompensation n d (k+1)=
        (rdAttemptTotalRate n d)⁻¹ • rdBracketDensity n d+
        rdAttemptKernel n d (rdOccupationCompensation n d k):=by
      funext S;simp [rdOccupationCompensation,div_eq_mul_inv,mul_comm]
    rw [h,map_add,map_smul,rdAttemptKernel_preserves_stationary n d hd,ih]
    push_cast
    simp only [smul_eq_mul,div_eq_mul_inv]
    ring

theorem rd_native_word_total_first_second (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)(S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d k (rdWeightedWordTotal d S)=0 ∧
    rdAttemptWordExpectation n d k (fun as=>(rdWeightedWordTotal d S as)^2)=
      rdOccupationCompensation n d k S:=by
  let X:RDCurrentState n:=⟨S,0,0⟩
  have H:=rdCurrentIter_martingale_moments n d hd k X
  have HC:=rd_current_iter_compensator n d hd k X
  simp_rw [rd_current_iter_exact_word] at H HC
  have Hfirst: (fun as=>(rdAugmentedWordEnd d X as).current)=rdWeightedWordTotal d S:=by
    funext as;rw [rd_augmented_word_current];simp [X]
  simp only [X,zero_pow (by decide : 2≠0),sub_zero] at H HC
  change rdAttemptWordExpectation n d k (fun as=>(rdAugmentedWordEnd d X as).current)=0 ∧
      rdAttemptWordExpectation n d k (fun as=>(rdAugmentedWordEnd d X as).current^2-
        (rdAugmentedWordEnd d X as).quadraticCompensator)=0 at H
  change rdAttemptWordExpectation n d k (fun as=>(rdAugmentedWordEnd d X as).quadraticCompensator)=
      0+rdOccupationCompensation n d k S at HC
  rw [← Hfirst]
  constructor
  · exact H.1
  · have hsub: (fun as=>(rdAugmentedWordEnd d X as).current^2-
      (rdAugmentedWordEnd d X as).quadraticCompensator)=
      (fun as=>(rdAugmentedWordEnd d X as).current^2+
        (-(rdAugmentedWordEnd d X as).quadraticCompensator)):=by funext as;ring
    have HH:=H.2
    rw [hsub,rd_attempt_word_expectation_add] at HH
    have hcancel:rdAttemptWordExpectation n d k (fun as=>-(rdAugmentedWordEnd d X as).quadraticCompensator)+
      rdAttemptWordExpectation n d k (fun as=>(rdAugmentedWordEnd d X as).quadraticCompensator)=0:=by
      rw [←rd_attempt_word_expectation_add]
      simp only [neg_add_cancel]
      exact rd_attempt_word_expectation_zero _ _ _
    linarith

theorem rd_native_stationary_word_second (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ):
    rdExpectation (occDensity d) (fun S=>rdAttemptWordExpectation n d k (fun as=>(rdWeightedWordTotal d S as)^2))=
    (k:ℝ)*(2*occDensity d*(1-occDensity d)/((n:ℝ)+2/(2*d+1)))/rdAttemptTotalRate n d:=by
  have H: (fun S=>rdAttemptWordExpectation n d k (fun as=>(rdWeightedWordTotal d S as)^2))=
      rdOccupationCompensation n d k:=by funext S;exact (rd_native_word_total_first_second n d hd k S).2
  rw [H,rd_stationary_compensator_mean n d hd,rd_actual_bracket_mean n d hd]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_augmented_word_current
#print axioms RubinsteinDuke.rd_current_iter_exact_word
#print axioms RubinsteinDuke.rd_native_word_total_first_second
#print axioms RubinsteinDuke.rd_native_stationary_word_second
