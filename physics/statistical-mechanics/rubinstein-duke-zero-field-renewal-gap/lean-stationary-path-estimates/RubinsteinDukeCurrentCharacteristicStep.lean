import RubinsteinDukePolygonTightness
open Finset
namespace RubinsteinDuke

theorem rd_complex_exp_third_remainder (z:ℂ)(h:‖z‖≤1):
    ‖Complex.exp z-(1+z+z^2/2)‖≤‖z‖^3:=by
  have H:=Complex.exp_bound (x:=z) h (n:=3) (by decide)
  have hs:(∑ k∈Finset.range 3,z^k/(k.factorial:ℂ))=1+z+z^2/2:=by
    norm_num [Finset.sum_range_succ]
  rw [hs] at H
  norm_num [Nat.factorial] at H
  have hn:0≤‖z‖^3:=by positivity
  linarith

theorem rd_imaginary_exp_third_remainder (x:ℝ)(h:|x|≤1):
    ‖Complex.exp ((x:ℂ)*Complex.I)-(1+(x:ℂ)*Complex.I-(x:ℂ)^2/2)‖≤|x|^3:=by
  have hn:‖(x:ℂ)*Complex.I‖=|x|:=by simp [Real.norm_eq_abs]
  have H:=rd_complex_exp_third_remainder ((x:ℂ)*Complex.I) (hn.trans_le h)
  rw [hn] at H
  have E:1+(x:ℂ)*Complex.I+((x:ℂ)*Complex.I)^2/2=
    1+(x:ℂ)*Complex.I-(x:ℂ)^2/2:=by
      rw [mul_pow,Complex.I_sq]
      ring
  rwa [E] at H

noncomputable def rdScaledConditionalVariance (n:ℕ)(d:ℝ)(S:Finset (Fin (n+1))):ℝ:=
    rdBracketDensity n d S/rdAttemptTotalRate n d/(rdLength n)^2

theorem rd_scaled_conditional_variance_exact (n:ℕ)(d:ℝ)(S:Finset (Fin (n+1))):
    ∑ a:RDAttempt n,rdAttemptProbability d a*(rdAttemptCurrentIncrement d S a/rdLength n)^2=
      rdScaledConditionalVariance n d S:=by
  simp_rw [div_pow,←mul_div_assoc]
  rw [←Finset.sum_div,rdAttemptProbability_square]
  rfl

theorem rd_scaled_conditional_variance_bounds (n:ℕ)(hn:1≤n)(d:ℝ)(hd:0≤d)(S:Finset (Fin (n+1))):
    0≤rdScaledConditionalVariance n d S ∧
      rdScaledConditionalVariance n d S≤(rdScaledJumpBound n)^2:=by
  rw [←rd_scaled_conditional_variance_exact]
  exact ⟨Finset.sum_nonneg (fun a _=>mul_nonneg (rdAttemptProbability_nonnegative d hd a) (sq_nonneg _)),
    rd_scaled_step_square_bound n hn d hd S⟩

noncomputable def rdActualCharacteristicFactor (n:ℕ)(d θ:ℝ)(S:Finset (Fin (n+1))):ℂ:=
    ∑ a:RDAttempt n,(rdAttemptProbability d a:ℂ)*
      Complex.exp ((θ*(rdAttemptCurrentIncrement d S a/rdLength n):ℝ)*Complex.I)

/-- The actual conditional characteristic factor has the exact centered
quadratic term and a uniform cubic remainder for every occupation. -/
theorem rd_actual_characteristic_factor_third_error (n:ℕ)(hn:1≤n)(d θ:ℝ)(hd:0≤d)
    (hθ:|θ| *rdScaledJumpBound n≤1)(S:Finset (Fin (n+1))):
    ‖rdActualCharacteristicFactor n d θ S-(1-(θ:ℂ)^2*(rdScaledConditionalVariance n d S:ℂ)/2)‖≤
      |θ| ^3*(rdScaledJumpBound n)^3:=by
  let u:=fun a:RDAttempt n=>rdAttemptCurrentIncrement d S a/rdLength n
  let p:=fun a:RDAttempt n=>rdAttemptProbability d a
  let b:=rdScaledJumpBound n
  let G:=fun a:RDAttempt n=>
    1+(θ:ℂ)*(u a:ℂ)*Complex.I-(θ:ℂ)^2*(u a:ℂ)^2/2
  have hp:∀ a,0≤p a:=fun a=>rdAttemptProbability_nonnegative d hd a
  have hsum:∑ a:RDAttempt n,(p a:ℂ)=1:=by
    exact_mod_cast rdAttemptProbability_sum n d hd
  have hzero:∑ a:RDAttempt n,(p a:ℂ)*(u a:ℂ)=0:=by
    exact_mod_cast rd_scaled_step_zero n d hd S
  have hv:∑ a:RDAttempt n,(p a:ℂ)*(u a:ℂ)^2=(rdScaledConditionalVariance n d S:ℂ):=by
    exact_mod_cast rd_scaled_conditional_variance_exact n d S
  have hG:∑ a:RDAttempt n,(p a:ℂ)*G a=1-(θ:ℂ)^2*(rdScaledConditionalVariance n d S:ℂ)/2:=by
    have H:∀ a:RDAttempt n,(p a:ℂ)*G a=(p a:ℂ)+
      ((θ:ℂ)*Complex.I)*((p a:ℂ)*(u a:ℂ))-((θ:ℂ)^2/2)*((p a:ℂ)*(u a:ℂ)^2):=by
      intro a;unfold G;ring
    simp_rw [H,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hsum,hzero,hv]
    ring
  change ‖(∑ a:RDAttempt n,(p a:ℂ)*Complex.exp ((θ*u a:ℝ)*Complex.I))-
    (1-(θ:ℂ)^2*(rdScaledConditionalVariance n d S:ℂ)/2)‖≤|θ| ^3*b^3
  rw [←hG,←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  refine (norm_sum_le _ _).trans ?_
  have H:∀ a:RDAttempt n,‖Complex.exp ((θ*u a:ℝ)*Complex.I)-G a‖≤|θ| ^3*b^3:=by
    intro a
    have hu:|u a| ≤b:=rd_scaled_current_jump_bound n hn d hd S a
    have hh:|θ*u a| ≤1:=(by rw [abs_mul];exact (mul_le_mul_of_nonneg_left hu (abs_nonneg θ)).trans hθ)
    have HH:=rd_imaginary_exp_third_remainder (θ*u a) hh
    rw [abs_mul,mul_pow] at HH
    have HE:1+((θ*u a:ℝ):ℂ)*Complex.I-((θ*u a:ℝ):ℂ)^2/2=G a:=by
      unfold G;push_cast;ring
    rw [HE] at HH
    exact HH.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu _) (by positivity))
  calc
    _≤∑ a:RDAttempt n,p a*(|θ| ^3*b^3):=by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp a)]
      exact mul_le_mul_of_nonneg_left (H a) (hp a)
    _=_:=by
      rw [←Finset.sum_mul,rdAttemptProbability_sum n d hd,one_mul]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_complex_exp_third_remainder
#print axioms RubinsteinDuke.rd_scaled_conditional_variance_exact
#print axioms RubinsteinDuke.rd_actual_characteristic_factor_third_error
