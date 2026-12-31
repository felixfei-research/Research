import BaurActualGroundTransform

/-! Literal radii, r^m exp(-Br²/4) factor, actual derivative in the
radial coordinate and exact measure change r dr=dx/B. -/
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def actualX (B r:ℝ):ℝ:=B*r^2/2
def actualRadius (B x:ℝ):ℝ:=Real.sqrt (2*x/B)
def actualG (B:ℝ) (m:ℕ) (r:ℝ):ℝ:=r^m*Real.exp (-B*r^2/4)
def actualSlope (B:ℝ) (m:ℕ) (r:ℝ):ℝ:=(m:ℝ)/r-B*r/2
def actualRadialTrial (B:ℝ) (m:ℕ) (v:ℝ→ℝ) (r:ℝ):ℝ:=actualG B m r*v (actualX B r)
def actualRadialTrialDerivative (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ) (r:ℝ):ℝ:=
    actualG B m r*(actualSlope B m r*v (actualX B r)+B*r*dv (actualX B r))
def actualRadialEnergy (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ) (r:ℝ):ℝ:=
    (actualRadialTrialDerivative B m v dv r)^2+(actualSlope B m r)^2*(actualRadialTrial B m v r)^2

theorem actual_radius_positive (B x:ℝ) (hB:0<B) (hx:0<x):0<actualRadius B x:=by
  unfold actualRadius; positivity

theorem actual_X_radius (B x:ℝ) (hB:0<B) (hx:0≤x):actualX B (actualRadius B x)=x:=by
  unfold actualX actualRadius
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem actual_X_derivative (B r:ℝ):HasDerivAt (actualX B) (B*r) r:=by
  have h:=(((hasDerivAt_id r).pow 2).const_mul B).div_const 2
  unfold actualX
  convert h using 1
  simp
  ring

theorem actual_G_derivative (B:ℝ) (m:ℕ) (r:ℝ) (hr:0<r):
    HasDerivAt (actualG B m) (actualSlope B m r*actualG B m r) r:=by
  have he:=((((hasDerivAt_id r).pow 2).const_mul (-B)).div_const 4).exp
  have hp:HasDerivAt (fun z:ℝ=>z^m) (((m:ℝ)/r)*r^m) r:=by
    have hn:HasDerivAt (fun z:ℝ=>z^m) ((m:ℝ)*r^(m-1)) r:=by simpa using (hasDerivAt_id r).pow m
    convert hn using 1
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.cast_succ,Nat.succ_sub_one,pow_succ]
      field_simp
  have h:=hp.mul he
  unfold actualSlope actualG
  convert h using 1
  simp
  ring

theorem actual_radial_trial_derivative (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ) (r:ℝ)
    (hr:0<r) (hv:HasDerivAt v (dv (actualX B r)) (actualX B r)):
    HasDerivAt (actualRadialTrial B m v) (actualRadialTrialDerivative B m v dv r) r:=by
  have hx:=actual_X_derivative B r
  have hg:=actual_G_derivative B m r hr
  have h:=hg.mul (hv.comp r hx)
  unfold actualRadialTrial actualRadialTrialDerivative
  convert h using 1
  simp only [Function.comp_apply]
  ring

theorem actual_G_squared (B:ℝ) (hB:0<B) (m:ℕ) (r:ℝ):
    (actualG B m r)^2=(2/B)^m*w m (actualX B r):=by
  have hs:(2/B)*actualX B r=r^2:=by unfold actualX; field_simp
  have he:(Real.exp (-B*r^2/4))^2=Real.exp (-actualX B r):=by
    rw [pow_two,←Real.exp_add]
    congr 1
    unfold actualX
    ring
  unfold actualG w
  rw [mul_pow,he,←mul_assoc,←mul_pow,hs,←pow_mul,←pow_mul]
  congr 2
  omega

theorem actual_radial_norm_density_identity (B:ℝ) (m:ℕ) (hB:0<B) (v:ℝ→ℝ) (r:ℝ):
    (actualRadialTrial B m v r)^2*r=
      ((2/B)^m/B)*(w m (actualX B r)*(v (actualX B r))^2)*(B*r):=by
  unfold actualRadialTrial
  rw [mul_pow,actual_G_squared B hB m r]
  field_simp

theorem actual_radial_energy_density_identity (B:ℝ) (m:ℕ) (hB:0<B) (v dv:ℝ→ℝ) (r:ℝ) (hr:0<r):
    actualRadialEnergy B m v dv r*r=
      ((2/B)^m/B)*actualMagneticXEnergy B m v dv (actualX B r)*(B*r):=by
  unfold actualRadialEnergy actualRadialTrialDerivative actualRadialTrial
  rw [mul_pow,mul_pow,actual_G_squared B hB m r]
  unfold actualMagneticXEnergy actualSlope actualX
  field_simp
  ring

theorem actual_radial_jacobian (B:ℝ) (hB:0<B) (l u:ℝ) (hl:0<l) (hlu:l≤u)
    (f:ℝ→ℝ) (hc:ContinuousOn f (actualX B '' uIcc l u)):
    (∫ r in l..u,f (actualX B r)*r)=(1/B)*(∫ x in actualX B l..actualX B u,f x):=by
  have h:=intervalIntegral.integral_comp_mul_deriv'
    (fun r (_:r∈uIcc l u)=>actual_X_derivative B r)
    (show ContinuousOn (fun r:ℝ=>B*r) (uIcc l u) by fun_prop) hc
  rw [←h,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp [Function.comp_def]
  field_simp

theorem actual_radial_norm_integral (B:ℝ) (m:ℕ) (hB:0<B) (v:ℝ→ℝ) (l u:ℝ)
    (hc:ContinuousOn (fun x=>w m x*(v x)^2) (actualX B '' uIcc l u)):
    (∫ r in l..u,(actualRadialTrial B m v r)^2*r)=
      ((2/B)^m/B)*(∫ x in actualX B l..actualX B u,w m x*(v x)^2):=by
  rw [←intervalIntegral.integral_comp_mul_deriv'
    (fun r (_:r∈uIcc l u)=>actual_X_derivative B r)
    (show ContinuousOn (fun r:ℝ=>B*r) (uIcc l u) by fun_prop) hc,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only [Function.comp_apply]
  rw [actual_radial_norm_density_identity B m hB v r]
  ring

theorem actual_radial_energy_integral (B:ℝ) (m:ℕ) (hB:0<B) (v dv:ℝ→ℝ) (l u:ℝ)
    (hl:0<l) (hlu:l≤u)
    (hc:ContinuousOn (actualMagneticXEnergy B m v dv) (actualX B '' uIcc l u)):
    (∫ r in l..u,actualRadialEnergy B m v dv r*r)=
      ((2/B)^m/B)*(∫ x in actualX B l..actualX B u,actualMagneticXEnergy B m v dv x):=by
  rw [←intervalIntegral.integral_comp_mul_deriv'
    (fun r (_:r∈uIcc l u)=>actual_X_derivative B r)
    (show ContinuousOn (fun r:ℝ=>B*r) (uIcc l u) by fun_prop) hc,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hlu] at hr
  dsimp only [Function.comp_apply]
  rw [actual_radial_energy_density_identity B m hB v dv r (hl.trans_le hr.1)]
  ring

#print axioms BaurAnnulus.actual_radius_positive
#print axioms BaurAnnulus.actual_X_radius
#print axioms BaurAnnulus.actual_X_derivative
#print axioms BaurAnnulus.actual_G_derivative
#print axioms BaurAnnulus.actual_radial_trial_derivative
#print axioms BaurAnnulus.actual_G_squared
#print axioms BaurAnnulus.actual_radial_norm_density_identity
#print axioms BaurAnnulus.actual_radial_energy_density_identity
#print axioms BaurAnnulus.actual_radial_jacobian
#print axioms BaurAnnulus.actual_radial_norm_integral
#print axioms BaurAnnulus.actual_radial_energy_integral
end BaurAnnulus
