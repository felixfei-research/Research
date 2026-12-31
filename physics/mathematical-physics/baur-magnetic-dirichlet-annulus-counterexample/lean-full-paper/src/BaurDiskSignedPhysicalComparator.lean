import BaurActualSignedAngularEnergy

/-! Physical disk mass and magnetic energy for every integer angular
label and complex regular scalar profile. The negative-label shift
is derived directly from the actual polar potential. Both the zero
radius and the passage from the punctured disk to the real disk have
been treated by Lebesgue-null congruence, not hidden boundary terms. -/
set_option maxHeartbeats 10000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ENNReal ComplexConjugate
namespace BaurAnnulus

def actualDiskDomain (B:ℝ):Set ℂ:=Metric.ball 0 (actualRadius B 3)
def actualDiskMeasure (B:ℝ):Measure ℂ:=volume.restrict (actualDiskDomain B)

theorem actual_disk_domain_ae (B:ℝ):
    actualAnnulus 0 (actualRadius B 3)=ᵐ[(volume:Measure ℂ)] actualDiskDomain B:=by
  filter_upwards [actual_plane_norm_seam_null 0] with z hz
  have hp:0<‖z‖:=lt_of_le_of_ne (norm_nonneg z) hz.symm
  change (‖z‖∈Ioo 0 (actualRadius B 3))=(z∈Metric.ball 0 (actualRadius B 3))
  simp [Metric.mem_ball,dist_zero_right,hp]

def actualDiskComplexRe (v:ℝ→ℂ):ℝ→ℝ:=fun x=>(v x).re
def actualDiskComplexIm (v:ℝ→ℂ):ℝ→ℝ:=fun x=>(v x).im
def actualDiskComplexU (B:ℝ) (m:ℕ) (v:ℝ→ℂ) (r:ℝ):ℂ:=
  (actualRadialTrial B m (actualDiskComplexRe v) r:ℂ)+
    (actualRadialTrial B m (actualDiskComplexIm v) r:ℂ)*Complex.I
def actualDiskComplexD (B:ℝ) (m:ℕ) (v:ℝ→ℂ) (r:ℝ):ℂ:=
  (actualRadialTrialDerivative B m (actualDiskComplexRe v) (deriv (actualDiskComplexRe v)) r:ℂ)+
    (actualRadialTrialDerivative B m (actualDiskComplexIm v) (deriv (actualDiskComplexIm v)) r:ℂ)*Complex.I

def actualDiskPhysicalMode (B:ℝ) (m:ℤ) (v:ℝ→ℂ):ℂ→ℂ:=
  actualPlaneMode m (actualDiskComplexU B m.natAbs v)
def actualDiskComplexN (m:ℕ) (v:ℝ→ℂ):ℝ:=
  actualDiskN m (actualDiskComplexRe v)+actualDiskN m (actualDiskComplexIm v)
def actualDiskComplexQ (m:ℕ) (v:ℝ→ℂ):ℝ:=
  actualDiskQ m (actualDiskComplexRe v)+actualDiskQ m (actualDiskComplexIm v)
def actualDiskModeMass (B:ℝ) (m:ℤ) (v:ℝ→ℂ):ℝ:=
  ∫ z,‖actualDiskPhysicalMode B m v z‖^2 ∂actualDiskMeasure B
def actualDiskModeEnergy (B:ℝ) (m:ℤ) (v:ℝ→ℂ):ℝ:=
  ∫ z,actualMagneticEnergyDensity B (actualDiskPhysicalMode B m v) z ∂actualDiskMeasure B
def actualDiskSectorShift (B:ℝ) (m:ℤ):ℝ:=
  if m<0 then 2*B*(m.natAbs:ℝ) else 0

theorem actual_complex_pair_sq (a b:ℝ):‖(a:ℂ)+(b:ℂ)*Complex.I‖^2=a^2+b^2:=by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  ring

theorem actual_disk_complex_projection_contDiff (v:ℝ→ℂ) {n:WithTop ℕ∞} (hv:ContDiff ℝ n v):
    ContDiff ℝ n (actualDiskComplexRe v)∧ContDiff ℝ n (actualDiskComplexIm v):=
  ⟨Complex.reCLM.contDiff.comp hv,Complex.imCLM.contDiff.comp hv⟩

theorem actual_disk_complex_U_derivative (B:ℝ) (m:ℕ) (v:ℝ→ℂ)
    (hv:ContDiff ℝ 1 v) (r:ℝ) (hr:0<r):
    HasDerivAt (actualDiskComplexU B m v) (actualDiskComplexD B m v r) r:=by
  have hR:=(actual_disk_complex_projection_contDiff v hv).1
  have hI:=(actual_disk_complex_projection_contDiff v hv).2
  have h₁:=actual_radial_trial_derivative B m (actualDiskComplexRe v)
    (deriv (actualDiskComplexRe v)) r hr ((hR.differentiable le_rfl (actualX B r)).hasDerivAt)
  have h₂:=actual_radial_trial_derivative B m (actualDiskComplexIm v)
    (deriv (actualDiskComplexIm v)) r hr ((hI.differentiable le_rfl (actualX B r)).hasDerivAt)
  exact h₁.ofReal_comp.add (h₂.ofReal_comp.mul_const Complex.I)

theorem actual_disk_signed_slope_sq (B:ℝ) (m:ℤ) (r:ℝ) (hr:0<r):
    (actualSignedSlope B m r)^2=(actualSlope B m.natAbs r)^2+actualDiskSectorShift B m:=by
  cases m with
  | ofNat k =>
    simp [actualSignedSlope,actualSlope,actualDiskSectorShift]
  | negSucc k =>
    simp [actualSignedSlope,actualSlope,actualDiskSectorShift,Int.cast_negSucc]
    field_simp
    ring

theorem actual_disk_radial_norm_integrable (B:ℝ) (m:ℕ) (v:ℝ→ℝ) (hv:Continuous v):
    IntervalIntegrable (fun r=>(actualRadialTrial B m v r)^2*r) volume 0 (actualRadius B 3):=by
  have hg:Continuous (actualG B m):=by unfold actualG; fun_prop
  have hx:Continuous (actualX B):=by unfold actualX; fun_prop
  exact (((hg.mul (hv.comp hx)).pow 2).mul continuous_id).intervalIntegrable _ _

theorem actual_disk_radial_energy_integrable (B:ℝ) (hB:0<B) (m:ℕ) (v dv:ℝ→ℝ)
    (hv:Continuous v) (hd:Continuous dv):
    IntervalIntegrable (fun r=>actualRadialEnergy B m v dv r*r) volume 0 (actualRadius B 3):=by
  let R:=actualRadius B 3
  let F:=fun r=>((2/B)^m/B)*actualDiskXEnergy B m v dv (actualX B r)*(B*r)
  have hx:Continuous (actualX B):=by unfold actualX; fun_prop
  have hc:Continuous F:=(continuous_const.mul ((actual_disk_X_energy_continuous B m v dv hv hd).comp hx)).mul
    (continuous_const.mul continuous_id)
  apply actual_interval_integrable_interior 0 R (actual_radius_positive B 3 hB (by norm_num)).le
    F _ _ (hc.intervalIntegrable _ _)
  intro r hr
  change F r=actualRadialEnergy B m v dv r*r
  rw [actual_radial_energy_density_identity B m hB v dv r hr.1]
  unfold F
  rw [actual_disk_X_energy_agrees B m v dv (actualX B r) (by
    unfold actualX
    have hrp:=hr.1
    positivity)]

theorem actual_disk_complex_radial_mass (B:ℝ) (hB:0<B) (m:ℕ) (v:ℝ→ℂ)
    (hv:ContDiff ℝ 1 v) (hout:v 3=0):
    (∫ r in (0:ℝ)..actualRadius B 3,‖actualDiskComplexU B m v r‖^2*r)=
      ((2/B)^m/B)*actualDiskComplexN m v:=by
  have hR:=(actual_disk_complex_projection_contDiff v hv).1
  have hI:=(actual_disk_complex_projection_contDiff v hv).2
  have houtR:actualDiskComplexRe v 3=0:=by simp [actualDiskComplexRe,hout]
  have houtI:actualDiskComplexIm v 3=0:=by simp [actualDiskComplexIm,hout]
  unfold actualDiskComplexU
  simp_rw [actual_complex_pair_sq,add_mul]
  rw [intervalIntegral.integral_add (actual_disk_radial_norm_integrable B m _ hR.continuous)
    (actual_disk_radial_norm_integrable B m _ hI.continuous),
    actual_disk_radial_mode_mass_eq B hB m _ hR houtR,
    actual_disk_radial_mode_mass_eq B hB m _ hI houtI]
  unfold actualDiskComplexN
  ring

theorem actual_disk_complex_radial_signed_energy (B:ℝ) (hB:0<B) (m:ℤ) (v:ℝ→ℂ)
    (hv:ContDiff ℝ 1 v) (hout:v 3=0):
    (∫ r in (0:ℝ)..actualRadius B 3,(‖actualDiskComplexD B m.natAbs v r‖^2+
      (actualSignedSlope B m r)^2*‖actualDiskComplexU B m.natAbs v r‖^2)*r)=
      ((2/B)^m.natAbs/B)*((B+actualDiskSectorShift B m)*actualDiskComplexN m.natAbs v+
        2*B*actualDiskComplexQ m.natAbs v):=by
  let k:=m.natAbs
  let vr:=actualDiskComplexRe v
  let vi:=actualDiskComplexIm v
  let R:=actualRadius B 3
  have hR:=(actual_disk_complex_projection_contDiff v hv).1
  have hI:=(actual_disk_complex_projection_contDiff v hv).2
  have houtR:vr 3=0:=by simp [vr,actualDiskComplexRe,hout]
  have houtI:vi 3=0:=by simp [vi,actualDiskComplexIm,hout]
  let eR:=fun r=>actualRadialEnergy B k vr (deriv vr) r*r
  let eI:=fun r=>actualRadialEnergy B k vi (deriv vi) r*r
  let nR:=fun r=>(actualRadialTrial B k vr r)^2*r
  let nI:=fun r=>(actualRadialTrial B k vi r)^2*r
  have hEq:EqOn
      (fun r=>(‖actualDiskComplexD B k v r‖^2+
        (actualSignedSlope B m r)^2*‖actualDiskComplexU B k v r‖^2)*r)
      (fun r=>eR r+eI r+actualDiskSectorShift B m*(nR r+nI r)) (Ioo (0:ℝ) R):=by
    intro r hr
    change (‖actualDiskComplexD B k v r‖^2+(actualSignedSlope B m r)^2*‖actualDiskComplexU B k v r‖^2)*r=eR r+eI r+actualDiskSectorShift B m*(nR r+nI r)
    unfold actualDiskComplexD actualDiskComplexU
    rw [actual_complex_pair_sq,actual_complex_pair_sq,actual_disk_signed_slope_sq B m r hr.1]
    unfold eR eI nR nI actualRadialEnergy
    unfold vr vi
    ring
  have heR:IntervalIntegrable eR volume 0 R:=actual_disk_radial_energy_integrable B hB k vr (deriv vr)
    hR.continuous (hR.continuous_deriv le_rfl)
  have heI:IntervalIntegrable eI volume 0 R:=actual_disk_radial_energy_integrable B hB k vi (deriv vi)
    hI.continuous (hI.continuous_deriv le_rfl)
  have hnR:IntervalIntegrable nR volume 0 R:=actual_disk_radial_norm_integrable B k vr hR.continuous
  have hnI:IntervalIntegrable nI volume 0 R:=actual_disk_radial_norm_integrable B k vi hI.continuous
  change (∫ r in (0:ℝ)..R,(‖actualDiskComplexD B k v r‖^2+
    (actualSignedSlope B m r)^2*‖actualDiskComplexU B k v r‖^2)*r)=_
  rw [actual_interval_integral_interior 0 R (actual_radius_positive B 3 hB (by norm_num)).le _ _ hEq,
    intervalIntegral.integral_add (heR.add heI) ((hnR.add hnI).const_mul (actualDiskSectorShift B m)),
    intervalIntegral.integral_add heR heI,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hnR hnI]
  unfold eR eI nR nI
  rw [actual_disk_radial_mode_energy_eq B hB k vr hR houtR,
    actual_disk_radial_mode_energy_eq B hB k vi hI houtI,
    actual_disk_radial_mode_mass_eq B hB k vr hR houtR,
    actual_disk_radial_mode_mass_eq B hB k vi hI houtI]
  unfold actualDiskComplexN actualDiskComplexQ
  change ((2/B)^k/B)*(B*actualDiskN k vr+2*B*actualDiskQ k vr)+
    ((2/B)^k/B)*(B*actualDiskN k vi+2*B*actualDiskQ k vi)+_ = _
  unfold vr vi k
  ring

theorem actual_disk_mode_mass_formula (B:ℝ) (hB:0<B) (m:ℤ) (v:ℝ→ℂ)
    (hv:ContDiff ℝ 1 v) (hout:v 3=0):
    actualDiskModeMass B m v=2*Real.pi*(((2/B)^m.natAbs/B)*actualDiskComplexN m.natAbs v):=by
  unfold actualDiskModeMass actualDiskMeasure actualDiskPhysicalMode
  rw [←setIntegral_congr_set (f:=fun z=>‖actualPlaneMode m (actualDiskComplexU B m.natAbs v) z‖^2)
    (actual_disk_domain_ae B),actual_plane_norm_complex 0 (actualRadius B 3) le_rfl,
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le
      (actual_radius_positive B 3 hB (by norm_num)).le,
    actual_disk_complex_radial_mass B hB _ v hv hout]

theorem actual_disk_mode_energy_formula (B:ℝ) (hB:0<B) (m:ℤ) (v:ℝ→ℂ)
    (hv:ContDiff ℝ 1 v) (hout:v 3=0):
    actualDiskModeEnergy B m v=2*Real.pi*(((2/B)^m.natAbs/B)*
      ((B+actualDiskSectorShift B m)*actualDiskComplexN m.natAbs v+
        2*B*actualDiskComplexQ m.natAbs v)):=by
  unfold actualDiskModeEnergy actualDiskMeasure actualDiskPhysicalMode
  rw [←setIntegral_congr_set (f:=actualMagneticEnergyDensity B (actualPlaneMode m (actualDiskComplexU B m.natAbs v)))
    (actual_disk_domain_ae B),
    actual_signed_plane_energy_complex B 0 (actualRadius B 3) 0 le_rfl m _ _
      (fun r hr _=>actual_disk_complex_U_derivative B m.natAbs v hv r hr.1),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le
      (actual_radius_positive B 3 hB (by norm_num)).le,
    actual_disk_complex_radial_signed_energy B hB m v hv hout]

theorem actual_disk_complex_Q_nonnegative (m:ℕ) (v:ℝ→ℂ):
    0≤actualDiskComplexQ m v:=
  add_nonneg (actual_disk_Q_nonnegative m _) (actual_disk_Q_nonnegative m _)

theorem actual_disk_complex_N_nonnegative (m:ℕ) (v:ℝ→ℂ):
    0≤actualDiskComplexN m v:=
  add_nonneg (actual_disk_N_nonnegative m _) (actual_disk_N_nonnegative m _)

theorem actual_disk_negative_sector_shift_lower (B:ℝ) (hB:0<B) (m:ℤ) (hm:m<0):
    2*B≤actualDiskSectorShift B m:=by
  unfold actualDiskSectorShift
  rw [if_pos hm]
  have hn:m.natAbs≥1:=by omega
  have hn':(1:ℝ)≤(m.natAbs:ℝ):=by exact_mod_cast hn
  nlinarith

theorem actual_disk_negative_mode_lower (B:ℝ) (hB:0<B) (m:ℤ) (hm:m<0) (v:ℝ→ℂ)
    (hv:ContDiff ℝ 1 v) (hout:v 3=0):
    3*B*actualDiskModeMass B m v≤actualDiskModeEnergy B m v:=by
  rw [actual_disk_mode_mass_formula B hB m v hv hout,
    actual_disk_mode_energy_formula B hB m v hv hout]
  have hN:=actual_disk_complex_N_nonnegative m.natAbs v
  have hQ:=actual_disk_complex_Q_nonnegative m.natAbs v
  have hshift:=actual_disk_negative_sector_shift_lower B hB m hm
  have h:3*B*actualDiskComplexN m.natAbs v≤
      (B+actualDiskSectorShift B m)*actualDiskComplexN m.natAbs v+
        2*B*actualDiskComplexQ m.natAbs v:=by
    nlinarith [mul_nonneg hN (sub_nonneg.mpr hshift),mul_nonneg (show 0≤2*B by positivity) hQ]
  have h':=mul_le_mul_of_nonneg_left h (show 0≤2*Real.pi*((2/B)^m.natAbs/B) by positivity)
  convert h' using 1 <;> ring

#print axioms BaurAnnulus.actual_disk_domain_ae
#print axioms BaurAnnulus.actual_complex_pair_sq
#print axioms BaurAnnulus.actual_disk_complex_projection_contDiff
#print axioms BaurAnnulus.actual_disk_complex_U_derivative
#print axioms BaurAnnulus.actual_disk_signed_slope_sq
#print axioms BaurAnnulus.actual_disk_radial_norm_integrable
#print axioms BaurAnnulus.actual_disk_radial_energy_integrable
#print axioms BaurAnnulus.actual_disk_complex_radial_mass
#print axioms BaurAnnulus.actual_disk_complex_radial_signed_energy
#print axioms BaurAnnulus.actual_disk_mode_mass_formula
#print axioms BaurAnnulus.actual_disk_mode_energy_formula
#print axioms BaurAnnulus.actual_disk_complex_Q_nonnegative
#print axioms BaurAnnulus.actual_disk_complex_N_nonnegative
#print axioms BaurAnnulus.actual_disk_negative_sector_shift_lower
#print axioms BaurAnnulus.actual_disk_negative_mode_lower
end BaurAnnulus
