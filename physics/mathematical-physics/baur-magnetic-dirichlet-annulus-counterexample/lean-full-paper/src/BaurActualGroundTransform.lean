import BaurPhysicalRayleigh

/-! Physical radial energy in the manuscript coordinate x=Br²/2.
The exact logarithmic derivative and boundary primitive are
calculated, not supplied. The factor from the radial Jacobian
and normalization of g_m is restored in the following module. -/
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def actualWeightDerivative (m:ℕ) (x:ℝ):ℝ:= ((m:ℝ)-x)/x*w m x

theorem actual_radial_weight_derivative (m:ℕ) (x:ℝ) (hx:0<x):
    HasDerivAt (w m) (actualWeightDerivative m x) x:=by
  cases m with
  | zero =>
    unfold actualWeightDerivative w
    have hn:=((hasDerivAt_id x).neg).exp
    convert hn using 1 <;> simp
    field_simp
  | succ m =>
    have h:=((hasDerivAt_id x).pow (m+1)).mul (((hasDerivAt_id x).neg).exp)
    unfold actualWeightDerivative w
    convert h using 1
    simp only [Nat.cast_succ, id_eq, Nat.add_sub_cancel, pow_succ, Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]
    field_simp
    ring

def actualGroundBoundary (m:ℕ) (v:ℝ→ℝ) (x:ℝ):ℝ:=((m:ℝ)-x)*w m x*(v x)^2

def actualMagneticXEnergy (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ) (x:ℝ):ℝ:=
  B*w m x*(2*x*(dv x+(((m:ℝ)-x)/(2*x))*v x)^2+
    (((m:ℝ)-x)^2/(2*x))*(v x)^2)

theorem actual_radial_ground_boundary_derivative (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ) (x:ℝ)
    (hx:0<x) (hv:HasDerivAt v (dv x) x):
    HasDerivAt (fun z=>B*actualGroundBoundary m v z)
      (actualMagneticXEnergy B m v dv x-B*w m x*(v x)^2-2*B*p m x*(dv x)^2) x:=by
  have hw:=actual_radial_weight_derivative m x hx
  have hf:=(((hasDerivAt_id x).const_sub (m:ℝ)).mul hw).mul (hv.pow 2)
  have hf':=hf.const_mul B
  unfold actualGroundBoundary
  convert hf' using 1
  unfold actualMagneticXEnergy actualWeightDerivative
  have hp:p m x=x*w m x:=by unfold p w; rw [pow_succ]; ring
  rw [hp]
  simp [Pi.mul_apply]
  field_simp
  ring

theorem actual_radial_ground_transform_interval (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ) (l u:ℝ)
    (hl:0<l) (hlu:l≤u)
    (hv:∀ x∈uIcc l u,HasDerivAt v (dv x) x)
    (hE:IntervalIntegrable (actualMagneticXEnergy B m v dv) volume l u)
    (hN:IntervalIntegrable (fun x=>w m x*(v x)^2) volume l u)
    (hQ:IntervalIntegrable (fun x=>p m x*(dv x)^2) volume l u):
    (∫ x in l..u,actualMagneticXEnergy B m v dv x)=
      B*(∫ x in l..u,w m x*(v x)^2)+2*B*(∫ x in l..u,p m x*(dv x)^2)+
      B*(actualGroundBoundary m v u-actualGroundBoundary m v l):=by
  have hder (x:ℝ) (hx:x∈uIcc l u):=actual_radial_ground_boundary_derivative B m v dv x
    (by rw [uIcc_of_le hlu] at hx; exact hl.trans_le hx.1) (hv x hx)
  have hi:IntervalIntegrable (fun x=>actualMagneticXEnergy B m v dv x-
      B*w m x*(v x)^2-2*B*p m x*(dv x)^2) volume l u:=by
    convert ((hE.sub (hN.const_mul B)).sub (hQ.const_mul (2*B))) using 1
    ext x
    ring
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
  have hNb:IntervalIntegrable (fun x=>B*w m x*(v x)^2) volume l u:=by
    convert hN.const_mul B using 1; ext x; ring
  have hQb:IntervalIntegrable (fun x=>2*B*p m x*(dv x)^2) volume l u:=by
    convert hQ.const_mul (2*B) using 1; ext x; ring
  rw [intervalIntegral.integral_sub (hE.sub hNb) hQb,intervalIntegral.integral_sub hE hNb] at hFTC
  have hn:(∫ x in l..u,B*w m x*(v x)^2)=B*(∫ x in l..u,w m x*(v x)^2):=by
    rw [←intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  have hq:(∫ x in l..u,2*B*p m x*(dv x)^2)=2*B*(∫ x in l..u,p m x*(dv x)^2):=by
    rw [←intervalIntegral.integral_const_mul]; congr 1; ext x; ring
  rw [hn,hq] at hFTC
  linarith

#print axioms BaurAnnulus.actual_radial_weight_derivative
#print axioms BaurAnnulus.actual_radial_ground_boundary_derivative
#print axioms BaurAnnulus.actual_radial_ground_transform_interval
end BaurAnnulus
