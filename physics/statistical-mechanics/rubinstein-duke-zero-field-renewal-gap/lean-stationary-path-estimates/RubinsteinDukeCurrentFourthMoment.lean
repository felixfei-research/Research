import RubinsteinDukeUniformPrefixBracket
open Finset
namespace RubinsteinDuke

theorem rd_current_kernel_mono (n:ℕ)(d:ℝ)(hd:0≤d)(F G:RDCurrentState n→ℝ)
    (h:∀ X,F X≤G X)(X:RDCurrentState n):
    rdCurrentKernel n d F X≤rdCurrentKernel n d G X:=by
  change (∑ a:RDAttempt n,rdAttemptProbability d a*F (rdAttemptCurrentNext d X a))≤
    ∑ a:RDAttempt n,rdAttemptProbability d a*G (rdAttemptCurrentNext d X a)
  exact Finset.sum_le_sum (fun a _=>mul_le_mul_of_nonneg_left (h _) (rdAttemptProbability_nonnegative d hd a))

theorem rd_current_kernel_constant (n:ℕ)(d:ℝ)(hd:0≤d)(c:ℝ)(X:RDCurrentState n):
    rdCurrentKernel n d (fun _=>c) X=c:=by
  change (∑ a:RDAttempt n,rdAttemptProbability d a*c)=c
  rw [←Finset.sum_mul,rdAttemptProbability_sum n d hd,one_mul]

noncomputable def rdCurrentScale (n:ℕ)(X:RDCurrentState n):ℝ:=X.current/rdLength n
noncomputable def rdScaledJumpBound (n:ℕ):ℝ:=2/(rdLength n)^2

theorem rd_fourth_step_scalar_bound (x u b:ℝ)(hb:0≤b)(hu:|u|≤b):
    (x+u)^4≤x^4+4*x^3*u+8*x^2*b^2+3*b^4:=by
  have hu2:u^2≤b^2:=by
    rw [←sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu _
  have hu4:u^4≤b^4:=by
    nlinarith only [mul_le_mul hu2 hu2 (sq_nonneg u) (sq_nonneg b)]
  have hc:4*x*u^3≤2*x^2*u^2+2*u^4:=by nlinarith [sq_nonneg (x*u-u^2)]
  have hx: x^2*u^2≤x^2*b^2:=mul_le_mul_of_nonneg_left hu2 (sq_nonneg x)
  nlinarith only [hu4,hc,hx]

theorem rd_scaled_step_zero (n:ℕ)(d:ℝ)(hd:0≤d)(S:Finset (Fin (n+1))):
    ∑ a:RDAttempt n,rdAttemptProbability d a*(rdAttemptCurrentIncrement d S a/rdLength n)=0:=by
  simp_rw [←mul_div_assoc]
  rw [←Finset.sum_div,rdAttemptProbability_mean n d hd,zero_div]

theorem rd_scaled_step_square_bound (n:ℕ)(hn:1≤n)(d:ℝ)(hd:0≤d)(S:Finset (Fin (n+1))):
    ∑ a:RDAttempt n,rdAttemptProbability d a*(rdAttemptCurrentIncrement d S a/rdLength n)^2≤
      (rdScaledJumpBound n)^2:=by
  have hB:0≤rdScaledJumpBound n:=by unfold rdScaledJumpBound;positivity
  calc
    _≤∑ a:RDAttempt n,rdAttemptProbability d a*(rdScaledJumpBound n)^2:=by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (rdAttemptProbability_nonnegative d hd a)
      rw [←sq_abs (rdAttemptCurrentIncrement d S a/rdLength n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (rd_scaled_current_jump_bound n hn d hd S a) _
    _=_:=by rw [←Finset.sum_mul,rdAttemptProbability_sum n d hd,one_mul]

theorem rd_current_kernel_scaled_square_bound (n:ℕ)(hn:1≤n)(d:ℝ)(hd:0≤d)(X:RDCurrentState n):
    rdCurrentKernel n d (fun Y=>(rdCurrentScale n Y)^2) X≤
      (rdCurrentScale n X)^2+(rdScaledJumpBound n)^2:=by
  let x:=rdCurrentScale n X
  let b:=rdScaledJumpBound n
  let u:=fun a:RDAttempt n=>rdAttemptCurrentIncrement d X.occupation a/rdLength n
  change (∑ a:RDAttempt n,rdAttemptProbability d a*((X.current+rdAttemptCurrentIncrement d X.occupation a)/rdLength n)^2)≤x^2+b^2
  simp_rw [add_div]
  change (∑ a:RDAttempt n,rdAttemptProbability d a*(x+u a)^2)≤x^2+b^2
  have H:∀ a:RDAttempt n,rdAttemptProbability d a*(x+u a)^2=
      rdAttemptProbability d a*x^2+(2*x)*(rdAttemptProbability d a*u a)+rdAttemptProbability d a*(u a)^2:=by
    intro a;ring
  simp_rw [H,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,rdAttemptProbability_sum n d hd,one_mul]
  have h0:∑ a:RDAttempt n,rdAttemptProbability d a*u a=0:=rd_scaled_step_zero n d hd _
  have h2:∑ a:RDAttempt n,rdAttemptProbability d a*(u a)^2≤b^2:=rd_scaled_step_square_bound n hn d hd _
  rw [h0,mul_zero,add_zero]
  exact add_le_add_left h2 _

theorem rd_current_kernel_scaled_fourth_bound (n:ℕ)(hn:1≤n)(d:ℝ)(hd:0≤d)(X:RDCurrentState n):
    rdCurrentKernel n d (fun Y=>(rdCurrentScale n Y)^4) X≤
      (rdCurrentScale n X)^4+8*(rdCurrentScale n X)^2*(rdScaledJumpBound n)^2+
      3*(rdScaledJumpBound n)^4:=by
  let x:=rdCurrentScale n X
  let b:=rdScaledJumpBound n
  let u:=fun a:RDAttempt n=>rdAttemptCurrentIncrement d X.occupation a/rdLength n
  have hb:0≤b:=by unfold b rdScaledJumpBound;positivity
  change (∑ a:RDAttempt n,rdAttemptProbability d a*((X.current+rdAttemptCurrentIncrement d X.occupation a)/rdLength n)^4)≤x^4+8*x^2*b^2+3*b^4
  simp_rw [add_div]
  change (∑ a:RDAttempt n,rdAttemptProbability d a*(x+u a)^4)≤_
  have H:∀ a:RDAttempt n,rdAttemptProbability d a*(x+u a)^4≤
      rdAttemptProbability d a*(x^4+8*x^2*b^2+3*b^4)+(4*x^3)*(rdAttemptProbability d a*u a):=by
    intro a
    have h:=rd_fourth_step_scalar_bound x (u a) b hb (rd_scaled_current_jump_bound n hn d hd X.occupation a)
    calc
      _≤rdAttemptProbability d a*(x^4+4*x^3*u a+8*x^2*b^2+3*b^4):=
        mul_le_mul_of_nonneg_left h (rdAttemptProbability_nonnegative d hd a)
      _=_:=by ring
  refine (Finset.sum_le_sum (fun a _=>H a)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,rdAttemptProbability_sum n d hd,one_mul]
  have h0:∑ a:RDAttempt n,rdAttemptProbability d a*u a=0:=rd_scaled_step_zero n d hd _
  rw [h0,mul_zero,add_zero]

theorem rd_current_iter_scaled_square_bound (n:ℕ)(hn:1≤n)(d:ℝ)(hd:0≤d)(k:ℕ)(X:RDCurrentState n):
    rdCurrentIter n d k (fun Y=>(rdCurrentScale n Y)^2) X≤
      (rdCurrentScale n X)^2+(k:ℝ)*(rdScaledJumpBound n)^2:=by
  let b:=rdScaledJumpBound n
  induction k generalizing X with
  | zero=>simp [rdCurrentIter]
  | succ k ih=>
    simp only [rdCurrentIter]
    have H:=rd_current_kernel_mono n d hd _ (fun Y=>(rdCurrentScale n Y)^2+(k:ℝ)*b^2) ih X
    have hfun:(fun Y:RDCurrentState n=>(rdCurrentScale n Y)^2+(k:ℝ)*b^2)=
        (fun Y=>(rdCurrentScale n Y)^2)+(fun _=>(k:ℝ)*b^2):=rfl
    rw [hfun,map_add,Pi.add_apply,rd_current_kernel_constant n d hd] at H
    have HS:=rd_current_kernel_scaled_square_bound n hn d hd X
    push_cast
    dsimp [b] at H
    linarith

theorem rd_current_iter_scaled_fourth_bound (n:ℕ)(hn:1≤n)(d:ℝ)(hd:0≤d)(k:ℕ)(X:RDCurrentState n):
    rdCurrentIter n d k (fun Y=>(rdCurrentScale n Y)^4) X≤
      (rdCurrentScale n X)^4+8*(k:ℝ)*(rdCurrentScale n X)^2*(rdScaledJumpBound n)^2+
      4*(k:ℝ)^2*(rdScaledJumpBound n)^4:=by
  let b:=rdScaledJumpBound n
  induction k generalizing X with
  | zero=>simp [rdCurrentIter]
  | succ k ih=>
    simp only [rdCurrentIter]
    have H:=rd_current_kernel_mono n d hd _ (fun Y=>(rdCurrentScale n Y)^4+
      8*(k:ℝ)*(rdCurrentScale n Y)^2*b^2+4*(k:ℝ)^2*b^4) ih X
    have hfun:(fun Y:RDCurrentState n=>(rdCurrentScale n Y)^4+
      8*(k:ℝ)*(rdCurrentScale n Y)^2*b^2+4*(k:ℝ)^2*b^4)=
      (fun Y=>(rdCurrentScale n Y)^4)+(8*(k:ℝ)*b^2) • (fun Y=>(rdCurrentScale n Y)^2)+
      (fun _=>4*(k:ℝ)^2*b^4):=by
        funext Y;simp;ring
    rw [hfun,map_add,map_add,map_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      rd_current_kernel_constant n d hd] at H
    have H4:=rd_current_kernel_scaled_fourth_bound n hn d hd X
    have H2:=mul_le_mul_of_nonneg_left (rd_current_kernel_scaled_square_bound n hn d hd X)
      (show 0≤8*(k:ℝ)*b^2 by positivity)
    push_cast
    change _≤(rdCurrentScale n X)^4+8*((k:ℝ)+1)*(rdCurrentScale n X)^2*b^2+4*((k:ℝ)+1)^2*b^4
    change rdCurrentKernel n d (fun Y=>(rdCurrentScale n Y)^4) X≤
      (rdCurrentScale n X)^4+8*(rdCurrentScale n X)^2*b^2+3*b^4 at H4
    change 8*(k:ℝ)*b^2*rdCurrentKernel n d (fun Y=>(rdCurrentScale n Y)^2) X≤
      8*(k:ℝ)*b^2*((rdCurrentScale n X)^2+b^2) at H2
    nlinarith only [H,H4,H2,sq_nonneg (b^2)]

theorem rd_native_word_scaled_fourth_bound (n:ℕ)(hn:1≤n)(d:ℝ)(hd:0≤d)(k:ℕ)(S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d k (fun as=>(rdWeightedWordTotal d S as/rdLength n)^4)≤
      4*(k:ℝ)^2*(rdScaledJumpBound n)^4:=by
  let X:RDCurrentState n:=⟨S,0,0⟩
  have H:=rd_current_iter_scaled_fourth_bound n hn d hd k X
  rw [rd_current_iter_exact_word] at H
  simp only [rdCurrentScale,rd_augmented_word_current,X,zero_add,zero_div,zero_pow (by decide : 4≠0),
    zero_pow (by decide : 2≠0),mul_zero] at H
  simpa using H

/-- Arbitrary-start conditional fourth moment on every deterministic
attempt block of cubic physical duration at most τ. The constant
depends only on d, not on n, initial occupation or block length. -/
theorem rd_native_word_cubic_fourth_bound (n:ℕ)(hn:1≤n)(d τ:ℝ)
    (hd:0≤d)(hτ:0≤τ)(k:ℕ)(hk:(k:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*τ)
    (S:Finset (Fin (n+1))):
    rdAttemptWordExpectation n d k (fun as=>(rdWeightedWordTotal d S as/rdLength n)^4)≤
      64*(1+2*(2*d+1))^2*τ^2:=by
  let L:=rdLength n
  let C:=1+2*(2*d+1)
  have hL:0<L:=rd_length_pos n
  have hC:0≤C:=by unfold C;positivity
  have hrate:rdAttemptTotalRate n d≤C*L:=by
    unfold rdAttemptTotalRate C L rdLength
    nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) hd]
  have hk':(k:ℝ)≤C*L^4*τ:=by
    have H:=mul_le_mul_of_nonneg_right hrate (mul_nonneg (pow_nonneg hL.le 3) hτ)
    exact hk.trans (by convert H using 1 <;> ring)
  have hk2:(k:ℝ)^2≤(C*L^4*τ)^2:=pow_le_pow_left₀ (Nat.cast_nonneg _) hk' _
  have H:=rd_native_word_scaled_fourth_bound n hn d hd k S
  change _≤4*(k:ℝ)^2*(2/L^2)^4 at H
  change _≤64*C^2*τ^2
  refine H.trans ?_
  calc
    _≤4*(C*L^4*τ)^2*(2/L^2)^4:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk2 (by norm_num)) (by positivity)
    _=_:=by field_simp [hL.ne'];ring


end RubinsteinDuke
#print axioms RubinsteinDuke.rd_current_kernel_scaled_square_bound
#print axioms RubinsteinDuke.rd_current_kernel_scaled_fourth_bound
#print axioms RubinsteinDuke.rd_current_iter_scaled_square_bound
#print axioms RubinsteinDuke.rd_current_iter_scaled_fourth_bound
#print axioms RubinsteinDuke.rd_native_word_scaled_fourth_bound

#print axioms RubinsteinDuke.rd_native_word_cubic_fourth_bound
