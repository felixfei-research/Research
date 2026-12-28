import RubinsteinDukeCharacteristicFiniteLimit
open Finset
namespace RubinsteinDuke

noncomputable def rdComplexWordExpectation (n:ℕ)(d:ℝ):ℕ→(List (RDAttempt n)→ℂ)→ℂ
 | 0,F=>F []
 | k+1,F=>∑ a:RDAttempt n,(rdAttemptProbability d a:ℂ)*
      rdComplexWordExpectation n d k (fun as=>F (a::as))

theorem rd_complex_current_iter_word (n:ℕ)(d:ℝ)(k:ℕ)(F:RDCurrentState n→ℂ)(X:RDCurrentState n):
    rdComplexCurrentIter n d k F X=rdComplexWordExpectation n d k (fun as=>F (rdAugmentedWordEnd d X as)):=by
  induction k generalizing X with
  | zero=>rfl
  | succ k ih=>
    simp only [rdComplexCurrentIter,rdComplexWordExpectation,rdComplexCurrentKernel,rdAugmentedWordEnd,ih]

theorem rd_complex_word_expectation_smul (n:ℕ)(d:ℝ)(k:ℕ)(c:ℂ)(F:List (RDAttempt n)→ℂ):
    rdComplexWordExpectation n d k (fun as=>c*F as)=c*rdComplexWordExpectation n d k F:=by
  induction k generalizing F with
  | zero=>rfl
  | succ k ih=>
    simp only [rdComplexWordExpectation,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring

theorem rd_complex_word_expectation_constant (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)(c:ℂ):
    rdComplexWordExpectation n d k (fun _=>c)=c:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [rdComplexWordExpectation,ih]
    rw [←Finset.sum_mul]
    have h:∑ a:RDAttempt n,(rdAttemptProbability d a:ℂ)=1:=by exact_mod_cast rdAttemptProbability_sum n d hd
    rw [h,one_mul]

theorem rd_complex_word_norm_diff (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)(F G:List (RDAttempt n)→ℂ):
    ‖rdComplexWordExpectation n d k F-rdComplexWordExpectation n d k G‖≤
      rdAttemptWordExpectation n d k (fun as=>‖F as-G as‖):=by
  induction k generalizing F G with
  | zero=>rfl
  | succ k ih=>
    simp only [rdComplexWordExpectation,rdAttemptWordExpectation]
    rw [←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    refine (norm_sum_le _ _).trans ?_
    have H:∀ a:RDAttempt n,‖(rdAttemptProbability d a:ℂ)*
        (rdComplexWordExpectation n d k (fun as=>F (a::as))-rdComplexWordExpectation n d k (fun as=>G (a::as)))‖≤
        rdAttemptProbability d a*rdAttemptWordExpectation n d k (fun as=>‖F (a::as)-G (a::as)‖):=by
      intro a
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rdAttemptProbability_nonnegative d hd a)]
      exact mul_le_mul_of_nonneg_left (ih _ _) (rdAttemptProbability_nonnegative d hd a)
    refine (Finset.sum_le_sum (fun a _=>H a)).trans_eq ?_
    simp_rw [rdAttemptProbability,div_mul_eq_mul_div,←Finset.sum_div]
    rfl

noncomputable def rdComplexStationaryWordExpectation (n:ℕ)(d:ℝ)(k:ℕ)
    (F:Finset (Fin (n+1))→List (RDAttempt n)→ℂ):ℂ:=
    ∑ S:Finset (Fin (n+1)),(rdProductWeight (occDensity d) S:ℂ)*rdComplexWordExpectation n d k (F S)

theorem rd_complex_stationary_word_smul (n:ℕ)(d:ℝ)(k:ℕ)(c:ℂ)
    (F:Finset (Fin (n+1))→List (RDAttempt n)→ℂ):
    rdComplexStationaryWordExpectation n d k (fun S as=>c*F S as)=
      c*rdComplexStationaryWordExpectation n d k F:=by
  unfold rdComplexStationaryWordExpectation
  simp_rw [rd_complex_word_expectation_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  ring

theorem rd_complex_stationary_word_constant (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)(c:ℂ):
    rdComplexStationaryWordExpectation n d k (fun _ _=>c)=c:=by
  unfold rdComplexStationaryWordExpectation
  simp_rw [rd_complex_word_expectation_constant n d hd,←Finset.sum_mul]
  have h:∑ S:Finset (Fin (n+1)),(rdProductWeight (occDensity d) S:ℂ)=1:=by
    have H:=rdExpectation_one (ι:=Fin (n+1)) (occDensity d)
    change (∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*1)=1 at H
    simp only [mul_one] at H
    exact_mod_cast H
  rw [h,one_mul]

theorem rd_complex_stationary_word_norm_diff (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)
    (F G:Finset (Fin (n+1))→List (RDAttempt n)→ℂ):
    ‖rdComplexStationaryWordExpectation n d k F-rdComplexStationaryWordExpectation n d k G‖≤
      rdExpectation (occDensity d) (fun S=>rdAttemptWordExpectation n d k (fun as=>‖F S as-G S as‖)):=by
  have hρ:=rdOccDensity_interval d hd
  unfold rdComplexStationaryWordExpectation
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  refine (norm_sum_le _ _).trans ?_
  change _≤∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*
      rdAttemptWordExpectation n d k (fun as=>‖F S as-G S as‖)
  apply Finset.sum_le_sum
  intro S _
  have hP:0≤rdProductWeight (occDensity d) S:=rdProductWeight_nonnegative _ hρ.1 hρ.2 S
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hP]
  exact mul_le_mul_of_nonneg_left (rd_complex_word_norm_diff n d hd k (F S) (G S)) hP

theorem rd_complex_stationary_word_uniform_diff_bound (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)
    (F G:Finset (Fin (n+1))→List (RDAttempt n)→ℂ)(M:ℝ)
    (h:∀ S,‖rdComplexWordExpectation n d k (F S)-rdComplexWordExpectation n d k (G S)‖≤M):
    ‖rdComplexStationaryWordExpectation n d k F-rdComplexStationaryWordExpectation n d k G‖≤M:=by
  have hρ:=rdOccDensity_interval d hd
  unfold rdComplexStationaryWordExpectation
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  refine (norm_sum_le _ _).trans ?_
  have H:∀ S:Finset (Fin (n+1)),‖(rdProductWeight (occDensity d) S:ℂ)*
      (rdComplexWordExpectation n d k (F S)-rdComplexWordExpectation n d k (G S))‖≤
      rdProductWeight (occDensity d) S*M:=by
    intro S
    have hP:0≤rdProductWeight (occDensity d) S:=rdProductWeight_nonnegative _ hρ.1 hρ.2 S
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hP]
    exact mul_le_mul_of_nonneg_left (h S) hP
  refine (Finset.sum_le_sum (fun S _=>H S)).trans_eq ?_
  rw [←Finset.sum_mul]
  have hsum:∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S=1:=by
    have H:=rdExpectation_one (ι:=Fin (n+1)) (occDensity d)
    change (∑ S:Finset (Fin (n+1)),rdProductWeight (occDensity d) S*1)=1 at H
    simpa using H
  rw [hsum,one_mul]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_complex_current_iter_word
#print axioms RubinsteinDuke.rd_complex_stationary_word_norm_diff
#print axioms RubinsteinDuke.rd_complex_stationary_word_uniform_diff_bound
