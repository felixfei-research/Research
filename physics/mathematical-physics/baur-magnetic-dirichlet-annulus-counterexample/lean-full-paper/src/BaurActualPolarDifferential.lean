import BaurActualAngularPlane

/-! The actual Cartesian mode is smooth away from the origin when its
radial amplitude is differentiable there. Radial and tangential
differentials are recovered from the genuine smooth polar curves.
This avoids treating an abstract angular derivative as the physical
gradient. -/
set_option maxHeartbeats 6000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ComplexConjugate
namespace BaurAnnulus

theorem actual_cartesian_phase (m:ℕ) (z:ℂ) (hz:z≠0):
    actualAngularPhase (m:ℤ) (Complex.arg z)=
      ((starRingEnd ℂ) z / (‖z‖:ℂ))^m:=by
  have hn:(‖z‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hc:=congrArg (starRingEnd ℂ) (Complex.norm_mul_exp_arg_mul_I z)
  rw [map_mul,Complex.conj_ofReal,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I] at hc
  have hq:(starRingEnd ℂ) z / (‖z‖:ℂ)=Complex.exp (-(Complex.arg z:ℂ)*Complex.I):=by
    apply (div_eq_iff hn).2
    rw [←hc]
    rw [mul_comm]
    congr 1
    ring
  rw [hq,←Complex.exp_nat_mul]
  unfold actualAngularPhase
  congr 1
  push_cast
  ring

theorem actual_complex_norm_differentiable (z:ℂ) (hz:z≠0):
    DifferentiableAt ℝ (fun w:ℂ=>‖w‖) z:=by
  have h: DifferentiableAt ℝ Complex.normSq z:=by
    rw [show Complex.normSq=(fun w:ℂ=>w.re*w.re+w.im*w.im) from funext Complex.normSq_apply]
    have hre:DifferentiableAt ℝ (fun w:ℂ=>w.re) z:=Complex.reCLM.differentiableAt
    have him:DifferentiableAt ℝ (fun w:ℂ=>w.im) z:=Complex.imCLM.differentiableAt
    exact (hre.mul hre).add (him.mul him)
  have hc:=((Real.hasDerivAt_sqrt (Complex.normSq_pos.mpr hz).ne').differentiableAt.comp z h)
  simpa [Complex.norm_def,Function.comp_def] using hc

theorem actual_plane_mode_differentiable (m:ℕ) (U:ℝ→ℂ) (z:ℂ) (hz:z≠0)
    (hU:DifferentiableAt ℝ U ‖z‖):
    DifferentiableAt ℝ (actualPlaneMode (m:ℤ) U) z:=by
  have hnorm:=actual_complex_norm_differentiable z hz
  have hnormC:DifferentiableAt ℝ (fun w:ℂ=>(‖w‖:ℂ)) z:=
    Complex.ofRealCLM.differentiableAt.comp z hnorm
  have hconj:DifferentiableAt ℝ (fun w:ℂ=>(starRingEnd ℂ) w) z:=
    Complex.conjCLE.differentiableAt
  have hne:(‖z‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hInv:DifferentiableAt ℝ (fun w:ℂ=>(‖w‖:ℂ)⁻¹) z:=
    hnormC.fun_inv hne
  have hquot:DifferentiableAt ℝ (fun w:ℂ=>(starRingEnd ℂ) w / (‖w‖:ℂ)) z:=by
    simpa only [div_eq_mul_inv] using hconj.mul hInv
  have hpow:DifferentiableAt ℝ (fun w:ℂ=>((starRingEnd ℂ) w / (‖w‖:ℂ))^m) z:=
    hquot.pow m
  have hcomp:DifferentiableAt ℝ (fun w:ℂ=>U ‖w‖) z:=hU.comp z hnorm
  have hh: DifferentiableAt ℝ
      (fun w:ℂ=>U ‖w‖ * ((starRingEnd ℂ) w / (‖w‖:ℂ))^m) z:=
    hcomp.mul hpow
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with w hw
  unfold actualPlaneMode
  rw [actual_cartesian_phase m w hw]

def actualRadialUnit (θ:ℝ):ℂ:=actualAngularPhase (-1) θ
def actualPolarPoint (r θ:ℝ):ℂ:=(r:ℂ)*actualRadialUnit θ

theorem actual_radial_unit_norm (θ:ℝ):‖actualRadialUnit θ‖=1:=
  actual_angular_phase_norm (-1) θ

theorem actual_polar_point_norm (r θ:ℝ) (hr:0≤r):
    ‖actualPolarPoint r θ‖=r:=by
  rw [actualPolarPoint,Complex.norm_mul,actual_radial_unit_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,mul_one]

theorem actual_polar_point_eq (r θ:ℝ):
    actualPolarPoint r θ=Complex.polarCoord.symm (r,θ):=by
  unfold actualPolarPoint actualRadialUnit actualAngularPhase
  rw [Complex.polarCoord_symm_apply]
  norm_num
  rw [mul_comm Complex.I,Complex.exp_mul_I]
  simp

theorem actual_polar_point_mode (m:ℕ) (U:ℝ→ℂ) (r θ:ℝ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi):
    actualPlaneMode (m:ℤ) U (actualPolarPoint r θ)=U r*actualAngularPhase (m:ℤ) θ:=by
  rw [actual_polar_point_eq]
  exact actual_polar_mode (m:ℤ) U (r,θ) ⟨hr,hθ⟩

theorem actual_polar_radial_differential (m:ℕ) (U:ℝ→ℂ) (r θ:ℝ) (d:ℂ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi) (hU:HasDerivAt U d r):
    (fderiv ℝ (actualPlaneMode (m:ℤ) U) (actualPolarPoint r θ)) (actualRadialUnit θ)
      = d*actualAngularPhase (m:ℤ) θ:=by
  have hn:=actual_polar_point_norm r θ hr.le
  have hz:actualPolarPoint r θ≠0:=by
    intro hz
    rw [hz,norm_zero] at hn
    linarith
  have hd:=actual_plane_mode_differentiable m U (actualPolarPoint r θ) hz
    (by rw [hn]; exact hU.differentiableAt)
  have hc:HasDerivAt (fun t:ℝ=>actualPolarPoint t θ) (actualRadialUnit θ) r:=by
    have hd0:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x:=r)).hasDerivAt
    simpa [actualPolarPoint] using hd0.mul_const (actualRadialUnit θ)
  have hdf:HasFDerivAt (actualPlaneMode (m:ℤ) U)
      (fderiv ℝ (actualPlaneMode (m:ℤ) U) (actualPolarPoint r θ)) (actualPolarPoint r θ):=
    hd.hasFDerivAt
  have h1:HasDerivAt (fun t:ℝ=>actualPlaneMode (m:ℤ) U (actualPolarPoint t θ))
      ((fderiv ℝ (actualPlaneMode (m:ℤ) U) (actualPolarPoint r θ)) (actualRadialUnit θ)) r:=
    by simpa only [Function.comp_def] using hdf.comp_hasDerivAt r hc
  have h2:HasDerivAt (fun t:ℝ=>actualPlaneMode (m:ℤ) U (actualPolarPoint t θ))
      (d*actualAngularPhase (m:ℤ) θ) r:=by
    apply (hU.mul_const (actualAngularPhase (m:ℤ) θ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with t ht
    exact actual_polar_point_mode m U t θ ht hθ
  exact h1.unique h2

theorem actual_polar_tangential_differential (m:ℕ) (U:ℝ→ℂ) (r θ:ℝ) (d:ℂ)
    (hr:0<r) (hθ:θ∈Ioo (-Real.pi) Real.pi) (hU:HasDerivAt U d r):
    (fderiv ℝ (actualPlaneMode (m:ℤ) U) (actualPolarPoint r θ))
      (Complex.I*actualRadialUnit θ)=
      (U r*(-(m:ℂ)*Complex.I*actualAngularPhase (m:ℤ) θ))/(r:ℂ):=by
  have hn:=actual_polar_point_norm r θ hr.le
  have hz:actualPolarPoint r θ≠0:=by
    intro hz
    rw [hz,norm_zero] at hn
    linarith
  have hd:=actual_plane_mode_differentiable m U (actualPolarPoint r θ) hz
    (by rw [hn]; exact hU.differentiableAt)
  have hu:HasDerivAt actualRadialUnit (Complex.I*actualRadialUnit θ) θ:=by
    unfold actualRadialUnit
    simpa using actual_angular_phase_derivative (-1) θ
  have hc:HasDerivAt (fun t:ℝ=>actualPolarPoint r t) ((r:ℂ)*(Complex.I*actualRadialUnit θ)) θ:=
    hu.const_mul (r:ℂ)
  have hdf:HasFDerivAt (actualPlaneMode (m:ℤ) U)
      (fderiv ℝ (actualPlaneMode (m:ℤ) U) (actualPolarPoint r θ)) (actualPolarPoint r θ):=
    hd.hasFDerivAt
  have h1:HasDerivAt (fun t:ℝ=>actualPlaneMode (m:ℤ) U (actualPolarPoint r t))
      ((fderiv ℝ (actualPlaneMode (m:ℤ) U) (actualPolarPoint r θ))
        ((r:ℂ)*(Complex.I*actualRadialUnit θ))) θ:=by simpa only [Function.comp_def] using hdf.comp_hasDerivAt θ hc
  have h2:HasDerivAt (fun t:ℝ=>actualPlaneMode (m:ℤ) U (actualPolarPoint r t))
      (U r*(-(m:ℂ)*Complex.I*actualAngularPhase (m:ℤ) θ)) θ:=by
    have hPhase:= (actual_angular_phase_derivative (m:ℤ) θ).const_mul (U r)
    apply (show HasDerivAt (fun t:ℝ=>U r*actualAngularPhase (m:ℤ) t)
      (U r*(-(m:ℂ)*Complex.I*actualAngularPhase (m:ℤ) θ)) θ by simpa using hPhase).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    exact actual_polar_point_mode m U r t hr ht
  have he:=h1.unique h2
  change (fderiv ℝ (actualPlaneMode (m:ℤ) U) (actualPolarPoint r θ))
    ((r:ℂ)*(Complex.I*actualRadialUnit θ)) = _ at he
  rw [←Complex.real_smul,map_smul,Complex.real_smul] at he
  apply (eq_div_iff (by exact_mod_cast hr.ne')).2
  simpa [mul_comm] using he

#print axioms BaurAnnulus.actual_cartesian_phase
#print axioms BaurAnnulus.actual_complex_norm_differentiable
#print axioms BaurAnnulus.actual_plane_mode_differentiable
#print axioms BaurAnnulus.actual_radial_unit_norm
#print axioms BaurAnnulus.actual_polar_point_norm
#print axioms BaurAnnulus.actual_polar_point_eq
#print axioms BaurAnnulus.actual_polar_point_mode
#print axioms BaurAnnulus.actual_polar_radial_differential
#print axioms BaurAnnulus.actual_polar_tangential_differential
end BaurAnnulus

