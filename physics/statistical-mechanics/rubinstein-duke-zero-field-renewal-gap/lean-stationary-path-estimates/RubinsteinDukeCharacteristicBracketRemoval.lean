import RubinsteinDukeComplexWordLaw
open Finset Filter
open scoped Topology
namespace RubinsteinDuke

noncomputable def rdNativeScaledWordBracket {n:ℕ}(d:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):ℝ:=
    rdNativeWordBracket d S as/(rdLength n)^2

theorem rd_native_scaled_word_bracket_bounds (n:ℕ)(hn:1≤n)(d:ℝ)(hd:0≤d)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    0≤rdNativeScaledWordBracket d S as ∧
      rdNativeScaledWordBracket d S as≤(as.length:ℝ)*(rdScaledJumpBound n)^2:=by
  induction as generalizing S with
  | nil=>simp [rdNativeScaledWordBracket,rdNativeWordBracket]
  | cons a as ih=>
    have H:=ih (rdAttemptNext S a)
    have hv:=rd_scaled_conditional_variance_bounds n hn d hd S
    have E:rdNativeScaledWordBracket d S (a::as)=
      rdScaledConditionalVariance n d S+rdNativeScaledWordBracket d (rdAttemptNext S a) as:=by
        simp [rdNativeScaledWordBracket,rdNativeWordBracket,rdScaledConditionalVariance,add_div]
    rw [E,List.length_cons]
    push_cast
    constructor
    · exact add_nonneg hv.1 H.1
    · linarith [hv.2,H.2]

theorem rd_native_scaled_word_bracket_cubic_bound (n:ℕ)(hn:1≤n)(d T:ℝ)(hd:0≤d)(hT:0≤T)
    (S:Finset (Fin (n+1)))(as:List (RDAttempt n))
    (hk:(as.length:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T):
    0≤rdNativeScaledWordBracket d S as ∧
      rdNativeScaledWordBracket d S as≤4*(1+2*(2*d+1))*T:=by
  let C:=1+2*(2*d+1)
  let L:=rdLength n
  let b:=rdScaledJumpBound n
  have hL:0<L:=rd_length_pos n
  have hrate:rdAttemptTotalRate n d≤C*L:=by
    unfold rdAttemptTotalRate C L rdLength
    nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) hd]
  have hk':(as.length:ℝ)≤C*L^4*T:=by
    have H:=mul_le_mul_of_nonneg_right hrate (mul_nonneg (pow_nonneg hL.le 3) hT)
    exact hk.trans (by convert H using 1 <;> ring)
  have H:=rd_native_scaled_word_bracket_bounds n hn d hd S as
  refine ⟨H.1,H.2.trans ?_⟩
  calc
    _≤C*L^4*T*b^2:=mul_le_mul_of_nonneg_right hk' (sq_nonneg _)
    _=4*C*T:=by unfold b rdScaledJumpBound;change C*L^4*T*(2/L^2)^2=4*C*T;field_simp [hL.ne'];ring
    _=_:=rfl

noncomputable def rdNativeWordCharacteristic {n:ℕ}(d θ:ℝ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):ℂ:=
    Complex.exp ((θ*(rdWeightedWordTotal d S as/rdLength n):ℝ)*Complex.I)

noncomputable def rdNativeWordCompensatedCharacteristic {n:ℕ}(d θ:ℝ)(S:Finset (Fin (n+1)))
    (as:List (RDAttempt n)):ℂ:=
    (Complex.exp ((θ^2/2*rdNativeScaledWordBracket d S as:ℝ):ℂ))*rdNativeWordCharacteristic d θ S as

theorem rd_native_word_compensated_terminal {n:ℕ}(d θ:ℝ)(S:Finset (Fin (n+1)))(as:List (RDAttempt n)):
    rdNativeWordCompensatedCharacteristic d θ S as=
      rdCompensatedCharacteristic n θ (rdAugmentedWordEnd d ⟨S,0,0⟩ as):=by
  unfold rdNativeWordCompensatedCharacteristic rdNativeWordCharacteristic rdCompensatedCharacteristic
    rdCurrentScale rdScaledCompensator rdNativeScaledWordBracket
  rw [rd_augmented_word_current,rd_augmented_word_bracket,←Complex.exp_add]
  simp only [zero_add]
  congr 1
  ring

noncomputable def rdStationaryCurrentCharacteristic (n:ℕ)(d θ:ℝ)(k:ℕ):ℂ:=
    rdComplexStationaryWordExpectation n d k (rdNativeWordCharacteristic d θ)

noncomputable def rdStationaryCompensatedCharacteristic (n:ℕ)(d θ:ℝ)(k:ℕ):ℂ:=
    rdComplexStationaryWordExpectation n d k (rdNativeWordCompensatedCharacteristic d θ)

theorem rd_stationary_compensated_characteristic_limit (d θ T:ℝ)(hd:0≤d)(hT:0≤T)
    (k:ℕ→ℕ)(hk:∀ᶠ n:ℕ in atTop,(k n:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T):
    Tendsto (fun n:ℕ=>rdStationaryCompensatedCharacteristic n d θ (k n)) atTop (𝓝 1):=by
  rw [Metric.tendsto_nhds]
  intro ζ hζ
  have H:=rd_compensated_characteristic_cubic_limit d θ T hd hT k hk (ζ/2) (by positivity)
  filter_upwards [H] with n hn
  have H1:=rd_complex_stationary_word_uniform_diff_bound n d hd (k n)
    (rdNativeWordCompensatedCharacteristic d θ) (fun _ _=>1) (ζ/2)
    (fun S=>by
      rw [rd_complex_word_expectation_constant n d hd]
      change ‖rdComplexWordExpectation n d (k n) (fun as=>rdNativeWordCompensatedCharacteristic d θ S as)-1‖≤ζ/2
      simp_rw [rd_native_word_compensated_terminal,←rd_complex_current_iter_word]
      exact (hn S).le)
  rw [rd_complex_stationary_word_constant n d hd] at H1
  rw [dist_eq_norm]
  exact H1.trans_lt (by linarith)

theorem rd_attempt_word_expectation_smul (n:ℕ)(d c:ℝ)(k:ℕ)(F:List (RDAttempt n)→ℝ):
    rdAttemptWordExpectation n d k (fun as=>c*F as)=c*rdAttemptWordExpectation n d k F:=by
  induction k generalizing F with
  | zero=>rfl
  | succ k ih=>
    simp only [rdAttemptWordExpectation,ih]
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    ring

theorem rd_exp_real_bracket_difference (q B v ε:ℝ)(hq:0≤q)(hε:0≤ε)(hsmall:q*ε≤1)
    (h:|B-v|≤ε):
    ‖Complex.exp ((q*B:ℝ):ℂ)-Complex.exp ((q*v:ℝ):ℂ)‖≤2*Real.exp (q*v)*q*ε:=by
  have hnorm:‖((q*(B-v):ℝ):ℂ)‖=q*|B-v|:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hq]
  have Hsmall:‖((q*(B-v):ℝ):ℂ)‖≤1:=by
    rw [hnorm]
    exact (mul_le_mul_of_nonneg_left h hq).trans hsmall
  have H:=Complex.norm_exp_sub_one_le Hsmall
  rw [hnorm] at H
  have E:Complex.exp ((q*B:ℝ):ℂ)-Complex.exp ((q*v:ℝ):ℂ)=
      Complex.exp ((q*v:ℝ):ℂ)*(Complex.exp ((q*(B-v):ℝ):ℂ)-1):=by
    rw [mul_sub,mul_one,←Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [E,norm_mul,Complex.norm_exp,Complex.ofReal_re]
  calc
    _≤Real.exp (q*v)*(2*(q*|B-v|)):=mul_le_mul_of_nonneg_left H (Real.exp_pos _).le
    _≤_:=by
      have H1:=mul_le_mul_of_nonneg_left h hq
      nlinarith [mul_le_mul_of_nonneg_left H1 (Real.exp_pos (q*v)).le]

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_native_scaled_word_bracket_cubic_bound
#print axioms RubinsteinDuke.rd_native_word_compensated_terminal
#print axioms RubinsteinDuke.rd_stationary_compensated_characteristic_limit
#print axioms RubinsteinDuke.rd_exp_real_bracket_difference
