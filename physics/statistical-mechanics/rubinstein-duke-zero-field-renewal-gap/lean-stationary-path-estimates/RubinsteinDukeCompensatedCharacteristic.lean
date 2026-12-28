import RubinsteinDukeCurrentCharacteristicStep
open Finset
namespace RubinsteinDuke

noncomputable def rdComplexCurrentKernel (n:ℕ)(d:ℝ)(F:RDCurrentState n→ℂ)(X:RDCurrentState n):ℂ:=
    ∑ a:RDAttempt n,(rdAttemptProbability d a:ℂ)*F (rdAttemptCurrentNext d X a)

noncomputable def rdComplexCurrentIter (n:ℕ)(d:ℝ):ℕ→(RDCurrentState n→ℂ)→RDCurrentState n→ℂ
 | 0,F=>F
 | k+1,F=>rdComplexCurrentKernel n d (rdComplexCurrentIter n d k F)

noncomputable def rdScaledCompensator (n:ℕ)(X:RDCurrentState n):ℝ:=X.quadraticCompensator/(rdLength n)^2

noncomputable def rdCompensatedCharacteristic (n:ℕ)(θ:ℝ)(X:RDCurrentState n):ℂ:=
    Complex.exp (((θ*rdCurrentScale n X:ℝ):ℂ)*Complex.I+
      ((θ^2/2*rdScaledCompensator n X:ℝ):ℂ))

theorem rd_scaled_compensator_next {n:ℕ}(d:ℝ)(X:RDCurrentState n)(a:RDAttempt n):
    rdScaledCompensator n (rdAttemptCurrentNext d X a)=
      rdScaledCompensator n X+rdScaledConditionalVariance n d X.occupation:=by
  simp [rdScaledCompensator,rdScaledConditionalVariance,rdAttemptCurrentNext,add_div]

theorem rd_compensated_characteristic_norm (n:ℕ)(θ:ℝ)(X:RDCurrentState n):
    ‖rdCompensatedCharacteristic n θ X‖=Real.exp (θ^2/2*rdScaledCompensator n X):=by
  rw [rdCompensatedCharacteristic,Complex.norm_exp]
  rw [Complex.add_re,Complex.ofReal_re,Complex.mul_re]
  simp

theorem rd_compensated_characteristic_step_factor (n:ℕ)(d θ:ℝ)(X:RDCurrentState n):
    rdComplexCurrentKernel n d (rdCompensatedCharacteristic n θ) X=
      rdCompensatedCharacteristic n θ X*
      (Complex.exp ((θ^2/2*rdScaledConditionalVariance n d X.occupation:ℝ):ℂ)*
      rdActualCharacteristicFactor n d θ X.occupation):=by
  have H:∀ a:RDAttempt n,rdCompensatedCharacteristic n θ (rdAttemptCurrentNext d X a)=
    rdCompensatedCharacteristic n θ X*
      (Complex.exp ((θ^2/2*rdScaledConditionalVariance n d X.occupation:ℝ):ℂ)*
      Complex.exp ((θ*(rdAttemptCurrentIncrement d X.occupation a/rdLength n):ℝ)*Complex.I)):=by
    intro a
    unfold rdCompensatedCharacteristic
    rw [rd_scaled_compensator_next,←Complex.exp_add,←Complex.exp_add]
    congr 1
    unfold rdCurrentScale
    simp only [rdAttemptCurrentNext,add_div]
    push_cast
    ring
  unfold rdComplexCurrentKernel rdActualCharacteristicFactor
  simp_rw [H]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- The actual exponential compensation cancels the quadratic
characteristic term; only cubic jumps and fourth-order variance remain. -/
theorem rd_actual_compensated_factor_error (n:ℕ)(hn:1≤n)(d θ:ℝ)(hd:0≤d)
    (hθ:|θ| * rdScaledJumpBound n≤1)(S:Finset (Fin (n+1))):
    ‖Complex.exp ((θ^2/2*rdScaledConditionalVariance n d S:ℝ):ℂ)*
      rdActualCharacteristicFactor n d θ S-1‖≤
      Real.exp (θ^2/2*(rdScaledJumpBound n)^2)*
        (|θ| ^3*(rdScaledJumpBound n)^3+(θ^2/2)^2*(rdScaledJumpBound n)^4):=by
  let b:=rdScaledJumpBound n
  let v:=rdScaledConditionalVariance n d S
  let q:=θ^2/2
  have hq:0≤q:=by unfold q;positivity
  have hv:=rd_scaled_conditional_variance_bounds n hn d hd S
  change 0≤v ∧ v≤b^2 at hv
  have hqb:0≤q*b^2:=by positivity
  have hqv:0≤q*v:=mul_nonneg hq hv.1
  have hqvB:q*v≤q*b^2:=mul_le_mul_of_nonneg_left hv.2 hq
  have hqB:q*b^2≤1:=by
    have hB:0≤b:=by unfold b rdScaledJumpBound;positivity
    have H:0≤|θ| *b:=mul_nonneg (abs_nonneg _) hB
    have H2:(|θ| *b)^2≤1^2:=pow_le_pow_left₀ H hθ _
    rw [mul_pow,sq_abs] at H2
    dsimp [q]
    nlinarith
  have hsmall:‖(-((q*v:ℝ):ℂ))‖≤1:=by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hqv]
    exact hqvB.trans hqB
  have HE:=Complex.norm_exp_sub_one_sub_id_le hsmall
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hqv] at HE
  have hR:‖1-((q*v:ℝ):ℂ)-Complex.exp (-((q*v:ℝ):ℂ))‖≤(q*v)^2:=by
    have H:1-((q*v:ℝ):ℂ)-Complex.exp (-((q*v:ℝ):ℂ))=
      -(Complex.exp (-((q*v:ℝ):ℂ))-1-(-((q*v:ℝ):ℂ))):=by ring
    rw [H,norm_neg]
    exact HE
  have Hchar:=rd_actual_characteristic_factor_third_error n hn d θ hd hθ S
  have hC:‖rdActualCharacteristicFactor n d θ S-(1-((q*v:ℝ):ℂ))‖≤|θ| ^3*b^3:=by
    convert Hchar using 1
    dsimp [q,v]
    push_cast
    ring
  change ‖Complex.exp ((q*v:ℝ):ℂ)*rdActualCharacteristicFactor n d θ S-1‖≤
    Real.exp (q*b^2)*(|θ| ^3*b^3+q^2*b^4)
  have E:Complex.exp ((q*v:ℝ):ℂ)*rdActualCharacteristicFactor n d θ S-1=
      Complex.exp ((q*v:ℝ):ℂ)*
        ((rdActualCharacteristicFactor n d θ S-(1-((q*v:ℝ):ℂ)))+
        (1-((q*v:ℝ):ℂ)-Complex.exp (-((q*v:ℝ):ℂ)))):=by
    rw [← show Complex.exp ((q*v:ℝ):ℂ)*Complex.exp (-((q*v:ℝ):ℂ))=1 by
      rw [←Complex.exp_add,add_neg_cancel,Complex.exp_zero]]
    ring
  rw [E,norm_mul,Complex.norm_exp,Complex.ofReal_re]
  have hV:(q*v)^2≤q^2*b^4:=by
    have H:=pow_le_pow_left₀ hqv hqvB 2
    nlinarith only [H]
  have hsum:‖(rdActualCharacteristicFactor n d θ S-(1-((q*v:ℝ):ℂ)))+
      (1-((q*v:ℝ):ℂ)-Complex.exp (-((q*v:ℝ):ℂ)))‖≤|θ| ^3*b^3+q^2*b^4:=
    (norm_add_le _ _).trans (add_le_add hC (hR.trans hV))
  calc
    _≤Real.exp (q*v)*(|θ| ^3*b^3+q^2*b^4):=mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _≤_:=mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hqvB) (by
      have hb:0≤b:=by unfold b rdScaledJumpBound;positivity
      positivity)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_scaled_compensator_next
#print axioms RubinsteinDuke.rd_compensated_characteristic_step_factor
#print axioms RubinsteinDuke.rd_actual_compensated_factor_error
