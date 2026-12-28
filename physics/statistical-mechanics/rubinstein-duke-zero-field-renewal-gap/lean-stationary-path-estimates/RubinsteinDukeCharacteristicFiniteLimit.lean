import RubinsteinDukeCharacteristicIteration
open Filter
open scoped Topology
namespace RubinsteinDuke

theorem rd_compensated_characteristic_cubic_error (n:ℕ)(hn:1≤n)(d θ T:ℝ)(hd:0≤d)(hT:0≤T)
    (hθ:|θ| * rdScaledJumpBound n≤1)(k:ℕ)
    (hk:(k:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T)(S:Finset (Fin (n+1))):
    ‖rdComplexCurrentIter n d k (rdCompensatedCharacteristic n θ) ⟨S,0,0⟩-1‖≤
      (1+2*(2*d+1))*T*Real.exp (θ^2/2*(4*(1+2*(2*d+1))*T))*
      (8*|θ|^3/(rdLength n)^2+16*(θ^2/2)^2/(rdLength n)^4):=by
  let L:=rdLength n
  let C:=1+2*(2*d+1)
  let q:=θ^2/2
  let b:=rdScaledJumpBound n
  let E:=rdCharacteristicLocalError n θ
  have hL:0<L:=rd_length_pos n
  have hC:0≤C:=by unfold C;positivity
  have hq:0≤q:=by unfold q;positivity
  have hE:0≤E:=rd_characteristic_local_error_nonneg n θ
  have hrate:rdAttemptTotalRate n d≤C*L:=by
    unfold rdAttemptTotalRate C L rdLength
    nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) hd]
  have hk':(k:ℝ)≤C*L^4*T:=by
    have H:=mul_le_mul_of_nonneg_right hrate (mul_nonneg (pow_nonneg hL.le 3) hT)
    exact hk.trans (by convert H using 1 <;> ring)
  have hb2:(k:ℝ)*b^2≤4*C*T:=by
    calc
      _≤C*L^4*T*b^2:=mul_le_mul_of_nonneg_right hk' (sq_nonneg _)
      _=_:=by unfold b rdScaledJumpBound;change C*L^4*T*(2/L^2)^2=4*C*T;field_simp [hL.ne'];ring
  have H:=rd_compensated_characteristic_initial_error n hn d θ hd hθ k S
  change _≤(k:ℝ)*Real.exp (q*((k:ℝ)*b^2))*E at H
  change _≤C*T*Real.exp (q*(4*C*T))*(8*|θ|^3/L^2+16*q^2/L^4)
  refine H.trans ?_
  calc
    _≤(C*L^4*T)*Real.exp (q*(4*C*T))*E:=mul_le_mul_of_nonneg_right
      (mul_le_mul hk' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb2 hq))
        (Real.exp_pos _).le (by positivity)) hE
    _=_:=by unfold E rdCharacteristicLocalError rdScaledJumpBound
            change C*L^4*T*Real.exp (q*(4*C*T))*(|θ|^3*(2/L^2)^3+q^2*(2/L^2)^4)=_
            field_simp [hL.ne'];ring

/-- The actual compensated characteristic expectation tends to one
at all deterministic attempt counts of order the cubic physical time,
uniform in initial occupation. This is an intermediate step, before
removing the random predictable compensator. -/
theorem rd_compensated_characteristic_cubic_limit (d θ T:ℝ)(hd:0≤d)(hT:0≤T)
    (k:ℕ→ℕ)(hk:∀ᶠ n:ℕ in atTop,(k n:ℝ)≤rdAttemptTotalRate n d*(rdLength n)^3*T):
    ∀ ζ:ℝ,0<ζ→∀ᶠ n:ℕ in atTop,∀ S:Finset (Fin (n+1)),
      ‖rdComplexCurrentIter n d (k n) (rdCompensatedCharacteristic n θ) ⟨S,0,0⟩-1‖<ζ:=by
  let C:=1+2*(2*d+1)
  let q:=θ^2/2
  have hL:Tendsto (fun n:ℕ=>rdLength n) atTop atTop:=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hI:Tendsto (fun n:ℕ=>(rdLength n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hL
  have hI2:=hI.pow 2
  have hI4:=hI.pow 4
  simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 4≠0)] at hI2 hI4
  have Hsmall:= (hI2.const_mul (8*|θ|^3)).add (hI4.const_mul (16*q^2))
  simp only [mul_zero,add_zero] at Hsmall
  have Hbig:=Hsmall.const_mul (C*T*Real.exp (q*(4*C*T)))
  simp only [mul_zero] at Hbig
  have hθev:=Filter.Tendsto.eventually_ge_atTop hL (max 1 (2*|θ|))
  intro ζ hζ
  have H:=Metric.tendsto_nhds.mp Hbig ζ hζ
  filter_upwards [H,hθev,hk,eventually_ge_atTop (1:ℕ)] with n hh hθn hkn hn S
  have hN:=rd_length_pos n
  have hN1:1≤rdLength n:=(le_max_left _ _).trans hθn
  have hNθ:2*|θ|≤rdLength n:=(le_max_right _ _).trans hθn
  have hθ':|θ| * rdScaledJumpBound n≤1:=by
    unfold rdScaledJumpBound
    rw [←mul_div_assoc,div_le_one₀ (pow_pos hN _)]
    nlinarith [mul_le_mul_of_nonneg_left hN1 hN.le]
  have HH:=rd_compensated_characteristic_cubic_error n hn d θ T hd hT hθ' (k n) hkn S
  rw [Real.dist_eq,sub_zero] at hh
  change |C*T*Real.exp (q*(4*C*T))*(8*|θ|^3*((rdLength n)⁻¹)^2+16*q^2*((rdLength n)⁻¹)^4)|<ζ at hh
  rw [inv_pow,inv_pow,←div_eq_mul_inv,←div_eq_mul_inv] at hh
  exact HH.trans_lt ((le_abs_self _).trans_lt hh)

end RubinsteinDuke
#print axioms RubinsteinDuke.rd_compensated_characteristic_cubic_error
#print axioms RubinsteinDuke.rd_compensated_characteristic_cubic_limit
