import RubinsteinDukeConditionalGaussianL1
open Finset
namespace RubinsteinDuke

noncomputable def rdComplexOccupationBlockKernel (n:ℕ)(d θ:ℝ)(k:ℕ)
    (F:Finset (Fin (n+1))→ℂ)(S:Finset (Fin (n+1))):ℂ:=
    rdComplexWordExpectation n d k (fun as=>rdNativeWordCharacteristic d θ S as*F (rdNativeOccupationEnd S as))

theorem rd_native_word_characteristic_norm {n:ℕ}(d θ:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    ‖rdNativeWordCharacteristic d θ S as‖=1:=by
  exact Complex.norm_exp_ofReal_mul_I _

theorem rd_complex_occupation_block_constant (n:ℕ)(d θ:ℝ)(k:ℕ)(c:ℂ)(S:Finset (Fin (n+1))):
    rdComplexOccupationBlockKernel n d θ k (fun _=>c) S=c*rdConditionalCurrentCharacteristic n d θ k S:=by
  unfold rdComplexOccupationBlockKernel rdConditionalCurrentCharacteristic
  rw [show (fun as:List (RDAttempt n)=>rdNativeWordCharacteristic d θ S as*c)=
      (fun as=>c*rdNativeWordCharacteristic d θ S as) by funext as;ring,
      rd_complex_word_expectation_smul]

noncomputable def rdOccupationWordIter (n:ℕ)(d:ℝ):ℕ→(Finset (Fin (n+1))→ℝ)→Finset (Fin (n+1))→ℝ
 | 0,F=>F
 | k+1,F=>rdAttemptKernel n d (rdOccupationWordIter n d k F)

theorem rd_occupation_word_iter_exact (n:ℕ)(d:ℝ)(k:ℕ)(F:Finset (Fin (n+1))→ℝ)(S:Finset (Fin (n+1))):
    rdOccupationWordIter n d k F S=
      rdAttemptWordExpectation n d k (fun as=>F (rdNativeOccupationEnd S as)):=by
  induction k generalizing S with
  | zero=>rfl
  | succ k ih=>
    simp only [rdOccupationWordIter,rdAttemptWordExpectation,rdNativeOccupationEnd]
    change (∑ a:RDAttempt n,rdAttemptProbability d a*rdOccupationWordIter n d k F (rdAttemptNext S a))=_
    simp_rw [ih,rdAttemptProbability,div_mul_eq_mul_div,← Finset.sum_div]
    rfl

theorem rd_stationary_occupation_word_iter (n:ℕ)(d:ℝ)(hd:0≤d)(k:ℕ)(F:Finset (Fin (n+1))→ℝ):
    rdExpectation (occDensity d) (fun S=>rdAttemptWordExpectation n d k (fun as=>F (rdNativeOccupationEnd S as)))=
      rdExpectation (occDensity d) F:=by
  simp_rw [←rd_occupation_word_iter_exact]
  induction k with
  | zero=>rfl
  | succ k ih=>
    have H:(fun S=>rdOccupationWordIter n d (k+1) F S)=rdAttemptKernel n d (rdOccupationWordIter n d k F):=rfl
    rw [H,rdAttemptKernel_preserves_stationary n d hd]
    exact ih

theorem rd_complex_block_L1_contraction (n:ℕ)(d θ:ℝ)(hd:0≤d)(k:ℕ)
    (F G:Finset (Fin (n+1))→ℂ):
    rdExpectation (occDensity d) (fun S=>
      ‖rdComplexOccupationBlockKernel n d θ k F S-rdComplexOccupationBlockKernel n d θ k G S‖)≤
      rdExpectation (occDensity d) (fun S=>‖F S-G S‖):=by
  have H:∀ S:Finset (Fin (n+1)),
      ‖rdComplexOccupationBlockKernel n d θ k F S-rdComplexOccupationBlockKernel n d θ k G S‖≤
      rdAttemptWordExpectation n d k (fun as=>‖F (rdNativeOccupationEnd S as)-G (rdNativeOccupationEnd S as)‖):=by
    intro S
    unfold rdComplexOccupationBlockKernel
    have H:=rd_complex_word_norm_diff n d hd k
      (fun as=>rdNativeWordCharacteristic d θ S as*F (rdNativeOccupationEnd S as))
      (fun as=>rdNativeWordCharacteristic d θ S as*G (rdNativeOccupationEnd S as))
    simp_rw [←mul_sub,norm_mul,rd_native_word_characteristic_norm,one_mul] at H
    exact H
  have hρ:=rdOccDensity_interval d hd
  have HH:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 _ _ H
  rw [rd_stationary_occupation_word_iter n d hd k (fun S=>‖F S-G S‖)] at HH
  exact HH

theorem rd_complex_block_L1_gaussian_error (n:ℕ)(d θ:ℝ)(hd:0≤d)(k:ℕ)
    (F:Finset (Fin (n+1))→ℂ)(c g:ℂ):
    rdExpectation (occDensity d) (fun S=>
      ‖rdComplexOccupationBlockKernel n d θ k F S-c*g‖)≤
      rdExpectation (occDensity d) (fun S=>‖F S-c‖)+
      ‖c‖*rdExpectation (occDensity d) (fun S=>‖rdConditionalCurrentCharacteristic n d θ k S-g‖):=by
  have H:∀ S:Finset (Fin (n+1)),
      ‖rdComplexOccupationBlockKernel n d θ k F S-c*g‖≤
        ‖rdComplexOccupationBlockKernel n d θ k F S-rdComplexOccupationBlockKernel n d θ k (fun _=>c) S‖+
        ‖c‖*‖rdConditionalCurrentCharacteristic n d θ k S-g‖:=by
    intro S
    rw [show rdComplexOccupationBlockKernel n d θ k F S-c*g=
      (rdComplexOccupationBlockKernel n d θ k F S-rdComplexOccupationBlockKernel n d θ k (fun _=>c) S)+
      (rdComplexOccupationBlockKernel n d θ k (fun _=>c) S-c*g) by ring]
    refine (norm_add_le _ _).trans_eq ?_
    rw [rd_complex_occupation_block_constant,←mul_sub,norm_mul]
  have hρ:=rdOccDensity_interval d hd
  have HH:=rdExpectation_mono (occDensity d) hρ.1 hρ.2 _ _ H
  change _≤rdExpectation (occDensity d)
    ((fun S=>‖rdComplexOccupationBlockKernel n d θ k F S-rdComplexOccupationBlockKernel n d θ k (fun _=>c) S‖)+
      ‖c‖ • (fun S=>‖rdConditionalCurrentCharacteristic n d θ k S-g‖)) at HH
  rw [map_add,map_smul,smul_eq_mul] at HH
  exact HH.trans (add_le_add_right (rd_complex_block_L1_contraction n d θ hd k F (fun _=>c)) _)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_stationary_occupation_word_iter
#print axioms RubinsteinDuke.rd_complex_block_L1_contraction
#print axioms RubinsteinDuke.rd_complex_block_L1_gaussian_error

