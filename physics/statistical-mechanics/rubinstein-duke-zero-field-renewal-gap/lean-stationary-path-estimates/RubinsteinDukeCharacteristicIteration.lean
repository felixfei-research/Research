import RubinsteinDukeCompensatedCharacteristic
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdCharacteristicLocalError (n:ℕ)(θ:ℝ):ℝ:=
    |θ|^3*(rdScaledJumpBound n)^3+(θ^2/2)^2*(rdScaledJumpBound n)^4

theorem rd_characteristic_local_error_nonneg (n:ℕ)(θ:ℝ):0≤rdCharacteristicLocalError n θ:=by
  have hb:0≤rdScaledJumpBound n:=by unfold rdScaledJumpBound;positivity
  unfold rdCharacteristicLocalError
  positivity

theorem rd_complex_current_kernel_norm_diff_bound (n:ℕ)(d:ℝ)(hd:0≤d)
    (F G:RDCurrentState n→ℂ)(X:RDCurrentState n)(M:ℝ)
    (h:∀ a:RDAttempt n,‖F (rdAttemptCurrentNext d X a)-G (rdAttemptCurrentNext d X a)‖≤M):
    ‖rdComplexCurrentKernel n d F X-rdComplexCurrentKernel n d G X‖≤M:=by
  unfold rdComplexCurrentKernel
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _≤∑ a:RDAttempt n,rdAttemptProbability d a*M:=by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rdAttemptProbability_nonnegative d hd a)]
      exact mul_le_mul_of_nonneg_left (h a) (rdAttemptProbability_nonnegative d hd a)
    _=_:=by rw [←Finset.sum_mul,rdAttemptProbability_sum n d hd,one_mul]

theorem rd_compensated_characteristic_kernel_error (n:ℕ)(hn:1≤n)(d θ:ℝ)(hd:0≤d)
    (hθ:|θ| * rdScaledJumpBound n≤1)(X:RDCurrentState n):
    ‖rdComplexCurrentKernel n d (rdCompensatedCharacteristic n θ) X-rdCompensatedCharacteristic n θ X‖≤
      Real.exp (θ^2/2*(rdScaledCompensator n X+(rdScaledJumpBound n)^2))*rdCharacteristicLocalError n θ:=by
  rw [rd_compensated_characteristic_step_factor]
  rw [←show rdCompensatedCharacteristic n θ X*
    (Complex.exp ((θ^2/2*rdScaledConditionalVariance n d X.occupation:ℝ):ℂ)*
      rdActualCharacteristicFactor n d θ X.occupation-1)=
    rdCompensatedCharacteristic n θ X*(Complex.exp ((θ^2/2*rdScaledConditionalVariance n d X.occupation:ℝ):ℂ)*
    rdActualCharacteristicFactor n d θ X.occupation)-rdCompensatedCharacteristic n θ X by ring,
    norm_mul,rd_compensated_characteristic_norm]
  have H:=rd_actual_compensated_factor_error n hn d θ hd hθ X.occupation
  refine (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq ?_
  unfold rdCharacteristicLocalError
  rw [show θ^2/2*(rdScaledCompensator n X+(rdScaledJumpBound n)^2)=
      θ^2/2*rdScaledCompensator n X+θ^2/2*(rdScaledJumpBound n)^2 by ring,
    Real.exp_add]
  ring

/-- Exact finite iteration bound for the compensated characteristic
function of the actual augmented native chain. -/
theorem rd_compensated_characteristic_iter_error (n:ℕ)(hn:1≤n)(d θ:ℝ)(hd:0≤d)
    (hθ:|θ| * rdScaledJumpBound n≤1)(k:ℕ)(X:RDCurrentState n):
    ‖rdComplexCurrentIter n d k (rdCompensatedCharacteristic n θ) X-rdCompensatedCharacteristic n θ X‖≤
      (k:ℝ)*Real.exp (θ^2/2*(rdScaledCompensator n X+(k:ℝ)*(rdScaledJumpBound n)^2))*rdCharacteristicLocalError n θ:=by
  let q:=θ^2/2
  let b:=rdScaledJumpBound n
  let E:=rdCharacteristicLocalError n θ
  let F:=rdCompensatedCharacteristic n θ
  have hq:0≤q:=by unfold q;positivity
  have hE:0≤E:=rd_characteristic_local_error_nonneg n θ
  induction k generalizing X with
  | zero=>simp [rdComplexCurrentIter]
  | succ k ih=>
    simp only [rdComplexCurrentIter]
    change ‖rdComplexCurrentKernel n d (rdComplexCurrentIter n d k F) X-F X‖≤
      ((k+1:ℕ):ℝ)*Real.exp (q*(rdScaledCompensator n X+((k+1:ℕ):ℝ)*b^2))*E
    push_cast
    let B:=rdScaledCompensator n X
    let R:=Real.exp (q*(B+((k:ℝ)+1)*b^2))
    have hR:0<R:=Real.exp_pos _
    have H:∀ a:RDAttempt n,‖rdComplexCurrentIter n d k F (rdAttemptCurrentNext d X a)-
      F (rdAttemptCurrentNext d X a)‖≤(k:ℝ)*R*E:=by
      intro a
      have HH:=ih (rdAttemptCurrentNext d X a)
      change _≤(k:ℝ)*Real.exp (q*(rdScaledCompensator n (rdAttemptCurrentNext d X a)+(k:ℝ)*b^2))*E at HH
      rw [rd_scaled_compensator_next] at HH
      have hv:rdScaledConditionalVariance n d X.occupation≤b^2:=(rd_scaled_conditional_variance_bounds n hn d hd _).2
      have hB:B+rdScaledConditionalVariance n d X.occupation+(k:ℝ)*b^2≤
        B+((k:ℝ)+1)*b^2:=by nlinarith only [hv]
      exact HH.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hB hq)) (Nat.cast_nonneg _)) hE)
    have H2:=rd_complex_current_kernel_norm_diff_bound n d hd _ _ X _ H
    have H1:=rd_compensated_characteristic_kernel_error n hn d θ hd hθ X
    change _≤Real.exp (q*(B+b^2))*E at H1
    have hR1:Real.exp (q*(B+b^2))≤R:=by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hq
      have H:0≤(k:ℝ)*b^2:=by positivity
      nlinarith only [H]
    rw [show rdComplexCurrentKernel n d (rdComplexCurrentIter n d k F) X-F X=
      (rdComplexCurrentKernel n d (rdComplexCurrentIter n d k F) X-rdComplexCurrentKernel n d F X)+
      (rdComplexCurrentKernel n d F X-F X) by ring]
    refine (norm_add_le _ _).trans ?_
    have H1':‖rdComplexCurrentKernel n d F X-F X‖≤R*E:=H1.trans (mul_le_mul_of_nonneg_right hR1 hE)
    exact (add_le_add H2 H1').trans_eq (by dsimp [R,B];ring)

theorem rd_compensated_characteristic_initial_error (n:ℕ)(hn:1≤n)(d θ:ℝ)(hd:0≤d)
    (hθ:|θ| * rdScaledJumpBound n≤1)(k:ℕ)(S:Finset (Fin (n+1))):
    ‖rdComplexCurrentIter n d k (rdCompensatedCharacteristic n θ) ⟨S,0,0⟩-1‖≤
      (k:ℝ)*Real.exp (θ^2/2*((k:ℝ)*(rdScaledJumpBound n)^2))*rdCharacteristicLocalError n θ:=by
  have H:=rd_compensated_characteristic_iter_error n hn d θ hd hθ k (⟨S,0,0⟩:RDCurrentState n)
  have hF:rdCompensatedCharacteristic n θ (⟨S,0,0⟩:RDCurrentState n)=1:=by
    simp [rdCompensatedCharacteristic,rdCurrentScale,rdScaledCompensator]
  simpa [hF,rdScaledCompensator] using H

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_compensated_characteristic_kernel_error
#print axioms RubinsteinDuke.rd_compensated_characteristic_iter_error
#print axioms RubinsteinDuke.rd_compensated_characteristic_initial_error
