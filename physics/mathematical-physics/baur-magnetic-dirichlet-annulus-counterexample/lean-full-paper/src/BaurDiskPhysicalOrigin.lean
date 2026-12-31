import BaurDiskWeightedComparator

/-! The actual disk physical radial identity including the origin.
The apparent x=0 singularity in the expanded magnetic expression is
removed explicitly by cancellation of the polynomial weight. The
actual Lebesgue integrals ignore the singleton endpoint, and the
ground boundary primitive is zero there for every nonnegative label. -/
set_option maxHeartbeats 9000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
namespace BaurAnnulus

def actualDiskXEnergy (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ) (x:ℝ):ℝ:=
  match m with
  | 0 => B*Real.exp (-x)*(2*x*(dv x)^2-2*x*v x*dv x+x*(v x)^2)
  | k+1 => B*Real.exp (-x)*(2*x^(k+2)*(dv x)^2+
      2*x^(k+1)*((k:ℝ)+1-x)*v x*dv x+
      x^k*((k:ℝ)+1-x)^2*(v x)^2)

theorem actual_disk_X_energy_agrees (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ) (x:ℝ) (hx:0<x):
    actualDiskXEnergy B m v dv x=actualMagneticXEnergy B m v dv x:=by
  cases m with
  | zero =>
    unfold actualDiskXEnergy actualMagneticXEnergy w
    simp only [Nat.cast_zero,zero_sub,pow_zero,one_mul]
    field_simp
    ring
  | succ k =>
    unfold actualDiskXEnergy actualMagneticXEnergy w
    simp only [Nat.cast_succ,pow_succ]
    field_simp
    ring

theorem actual_disk_X_energy_continuous (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ)
    (hv:Continuous v) (hd:Continuous dv):Continuous (actualDiskXEnergy B m v dv):=by
  cases m <;> unfold actualDiskXEnergy <;> fun_prop

theorem actual_disk_ground_boundary_zero_origin (m:ℕ) (v:ℝ→ℝ):
    actualGroundBoundary m v 0=0:=by
  cases m <;> simp [actualGroundBoundary,w,pow_succ]

theorem actual_disk_ground_transform_origin (B:ℝ) (m:ℕ) (v dv:ℝ→ℝ)
    (hv:Continuous v) (hd:Continuous dv) (hder:∀ x,HasDerivAt v (dv x) x)
    (hout:v 3=0):
    (∫ x in (0:ℝ)..3,actualDiskXEnergy B m v dv x)=
      B*(∫ x in (0:ℝ)..3,w m x*(v x)^2)+2*B*(∫ x in (0:ℝ)..3,p m x*(dv x)^2):=by
  have hcont:Continuous (fun x=>B*actualGroundBoundary m v x):=by
    unfold actualGroundBoundary
    exact continuous_const.mul (((continuous_const.sub continuous_id).mul (w_continuous m)).mul (hv.pow 2))
  have hder' (x:ℝ) (hx:x∈Ioo (0:ℝ) 3):
      HasDerivAt (fun z=>B*actualGroundBoundary m v z)
        (actualDiskXEnergy B m v dv x-B*w m x*(v x)^2-2*B*p m x*(dv x)^2) x:=by
    rw [actual_disk_X_energy_agrees B m v dv x hx.1]
    exact actual_radial_ground_boundary_derivative B m v dv x hx.1 (hder x)
  have hE:IntervalIntegrable (actualDiskXEnergy B m v dv) volume 0 3:=
    (actual_disk_X_energy_continuous B m v dv hv hd).intervalIntegrable _ _
  have hN:IntervalIntegrable (fun x=>B*w m x*(v x)^2) volume 0 3:=
    ((continuous_const.mul (w_continuous m)).mul (hv.pow 2)).intervalIntegrable _ _
  have hQ:IntervalIntegrable (fun x=>2*B*p m x*(dv x)^2) volume 0 3:=
    ((continuous_const.mul (p_continuous m)).mul (hd.pow 2)).intervalIntegrable _ _
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num:0≤(3:ℝ))
    hcont.continuousOn hder' ((hE.sub hN).sub hQ)
  rw [intervalIntegral.integral_sub (hE.sub hN) hQ,intervalIntegral.integral_sub hE hN,
    actual_disk_ground_boundary_zero_origin m v] at hFTC
  have hb:actualGroundBoundary m v 3=0:=by simp [actualGroundBoundary,hout]
  rw [hb] at hFTC
  have hN':(∫ x in (0:ℝ)..3,B*w m x*(v x)^2)=B*(∫ x in (0:ℝ)..3,w m x*(v x)^2):=by
    rw [←intervalIntegral.integral_const_mul]
    congr 1
    ext x
    ring
  have hQ':(∫ x in (0:ℝ)..3,2*B*p m x*(dv x)^2)=2*B*(∫ x in (0:ℝ)..3,p m x*(dv x)^2):=by
    rw [←intervalIntegral.integral_const_mul]
    congr 1
    ext x
    ring
  rw [hN',hQ'] at hFTC
  linarith

theorem actual_disk_X_zero (B:ℝ):actualX B 0=0:=by unfold actualX; ring

theorem actual_disk_radial_norm_energy (B:ℝ) (hB:0<B) (m:ℕ) (v dv:ℝ→ℝ)
    (hv:Continuous v) (hd:Continuous dv) (hder:∀ x,HasDerivAt v (dv x) x)
    (hout:v 3=0):
    (∫ r in (0:ℝ)..actualRadius B 3,(actualRadialTrial B m v r)^2*r)=
      ((2/B)^m/B)*(∫ x in (0:ℝ)..3,w m x*(v x)^2) ∧
    (∫ r in (0:ℝ)..actualRadius B 3,actualRadialEnergy B m v dv r*r)=
      ((2/B)^m/B)*(B*(∫ x in (0:ℝ)..3,w m x*(v x)^2)+
        2*B*(∫ x in (0:ℝ)..3,p m x*(dv x)^2)):=by
  let R:=actualRadius B 3
  have hR:0<R:=actual_radius_positive B 3 hB (by norm_num)
  have hXR:actualX B R=3:=actual_X_radius B 3 hB (by norm_num)
  have hN:Continuous (fun x=>w m x*(v x)^2):=(w_continuous m).mul (hv.pow 2)
  have hmass:=actual_radial_norm_integral B m hB v 0 R hN.continuousOn
  rw [actual_disk_X_zero B,hXR] at hmass
  refine ⟨hmass,?_⟩
  have he:=actual_disk_X_energy_continuous B m v dv hv hd
  have hsubst:=intervalIntegral.integral_comp_mul_deriv'
    (fun r (_:r∈uIcc (0:ℝ) R)=>actual_X_derivative B r)
    (show ContinuousOn (fun r:ℝ=>B*r) (uIcc (0:ℝ) R) by fun_prop)
    he.continuousOn
  rw [actual_disk_X_zero B,hXR] at hsubst
  have hid:(∫ r in (0:ℝ)..R,actualRadialEnergy B m v dv r*r)=
      ((2/B)^m/B)*(∫ x in (0:ℝ)..3,actualDiskXEnergy B m v dv x):=by
    rw [←hsubst,←intervalIntegral.integral_const_mul]
    apply actual_interval_integral_interior 0 R hR.le
    intro r hr
    dsimp only [Function.comp_apply]
    rw [actual_radial_energy_density_identity B m hB v dv r hr.1,
      actual_disk_X_energy_agrees B m v dv (actualX B r) (by
        unfold actualX
        have hrp:=hr.1
        positivity)]
    ring
  rw [hid,actual_disk_ground_transform_origin B m v dv hv hd hder hout]

theorem actual_disk_radial_mode_energy_eq (B:ℝ) (hB:0<B) (m:ℕ) (v:ℝ→ℝ)
    (hv:ContDiff ℝ 1 v) (hout:v 3=0):
    (∫ r in (0:ℝ)..actualRadius B 3,actualRadialEnergy B m v (deriv v) r*r)=
      ((2/B)^m/B)*(B*actualDiskN m v+2*B*actualDiskQ m v):=
  (actual_disk_radial_norm_energy B hB m v (deriv v) hv.continuous
    (hv.continuous_deriv le_rfl) (fun x=>(hv.differentiable le_rfl x).hasDerivAt) hout).2

theorem actual_disk_radial_mode_mass_eq (B:ℝ) (hB:0<B) (m:ℕ) (v:ℝ→ℝ)
    (hv:ContDiff ℝ 1 v) (hout:v 3=0):
    (∫ r in (0:ℝ)..actualRadius B 3,(actualRadialTrial B m v r)^2*r)=
      ((2/B)^m/B)*actualDiskN m v:=
  (actual_disk_radial_norm_energy B hB m v (deriv v) hv.continuous
    (hv.continuous_deriv le_rfl) (fun x=>(hv.differentiable le_rfl x).hasDerivAt) hout).1

theorem actual_disk_radial_ground_lower (B:ℝ) (hB:0<B) (m:ℕ) (v:ℝ→ℝ)
    (hv:ContDiff ℝ 1 v) (hout:v 3=0):
    B*(∫ r in (0:ℝ)..actualRadius B 3,(actualRadialTrial B m v r)^2*r)≤
      ∫ r in (0:ℝ)..actualRadius B 3,actualRadialEnergy B m v (deriv v) r*r:=by
  rw [actual_disk_radial_mode_mass_eq B hB m v hv hout,
    actual_disk_radial_mode_energy_eq B hB m v hv hout]
  have hf:0<((2/B)^m/B):=by positivity
  nlinarith [actual_disk_Q_nonnegative m v,
    mul_nonneg (show 0≤((2/B)^m/B)*(2*B) by positivity) (actual_disk_Q_nonnegative m v)]

theorem actual_disk_radial_constrained_lower (B:ℝ) (hB:0<B) (m:ℕ) (v:ℝ→ℝ)
    (hv:ActualDiskSmoothConstrained m v):
    3*B*(∫ r in (0:ℝ)..actualRadius B 3,(actualRadialTrial B m v r)^2*r)≤
      ∫ r in (0:ℝ)..actualRadius B 3,actualRadialEnergy B m v (deriv v) r*r:=by
  have hv₁:ContDiff ℝ 1 v:=hv.1.of_le (by norm_num)
  have hout:v 3=0:=hv.2.2.1 3 le_rfl
  rw [actual_disk_radial_mode_mass_eq B hB m v hv₁ hout,
    actual_disk_radial_mode_energy_eq B hB m v hv₁ hout]
  have hf:0<((2/B)^m/B):=by positivity
  have h:=mul_le_mul_of_nonneg_left (actual_disk_all_constrained_sectors m v hv)
    (show 0≤((2/B)^m/B)*(2*B) by positivity)
  nlinarith

#print axioms BaurAnnulus.actual_disk_X_energy_agrees
#print axioms BaurAnnulus.actual_disk_X_energy_continuous
#print axioms BaurAnnulus.actual_disk_ground_boundary_zero_origin
#print axioms BaurAnnulus.actual_disk_ground_transform_origin
#print axioms BaurAnnulus.actual_disk_radial_norm_energy
#print axioms BaurAnnulus.actual_disk_radial_mode_energy_eq
#print axioms BaurAnnulus.actual_disk_radial_mode_mass_eq
#print axioms BaurAnnulus.actual_disk_radial_ground_lower
#print axioms BaurAnnulus.actual_disk_radial_constrained_lower
end BaurAnnulus
