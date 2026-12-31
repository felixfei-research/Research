import BaurActualExplicitRadialWitness
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual complex magnetic angular phases and Euclidean-plane polar
coordinates. Orthogonality is derived from the integral of the complex
exponential. The planar identity uses the physical two-dimensional
Lebesgue measure, not a separately postulated product form. -/
set_option maxHeartbeats 6000000
noncomputable section
open MeasureTheory Set Real Filter intervalIntegral
open scoped ComplexConjugate
namespace BaurAnnulus

def actualAngularPhase (m:ℤ) (θ:ℝ):ℂ :=
  Complex.exp (-(m:ℂ)*Complex.I*(θ:ℂ))

theorem actual_angular_phase_norm (m:ℤ) (θ:ℝ):
    ‖actualAngularPhase m θ‖=1 :=by
  rw [actualAngularPhase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem actual_angular_phase_derivative (m:ℤ) (θ:ℝ):
    HasDerivAt (actualAngularPhase m)
      (-(m:ℂ)*Complex.I*actualAngularPhase m θ) θ :=by
  have hs:=((hasDerivAt_id (θ:ℂ)).const_mul (-(m:ℂ)*Complex.I)).comp_ofReal
  have h:=(Complex.hasDerivAt_exp _).comp θ hs
  unfold actualAngularPhase
  simpa [Function.comp_def,mul_assoc,mul_comm,mul_left_comm] using h

theorem actual_angular_phase_conj_mul (m n:ℤ) (θ:ℝ):
    (starRingEnd ℂ) (actualAngularPhase m θ) * actualAngularPhase n θ =
      actualAngularPhase (n-m) θ :=by
  unfold actualAngularPhase
  rw [←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp
  push_cast
  ring

theorem actual_angular_phase_interval_integral (m:ℤ):
    (∫ θ in -Real.pi..Real.pi,actualAngularPhase m θ) =
      if m=0 then (2*(Real.pi:ℂ)) else (0:ℂ) :=by
  by_cases hm:m=0
  · subst m
    simp [actualAngularPhase,intervalIntegral.integral_const,two_mul]
  · rw [if_neg hm]
    simp only [actualAngularPhase]
    have hc:-(m:ℂ)*Complex.I≠0:=by exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hm)) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hperiod:Complex.exp (-(m:ℂ)*(2*(Real.pi:ℂ)*Complex.I))=1:=by
      simpa [Int.cast_neg] using Complex.exp_int_mul_two_pi_mul_I (-m)
    have he:-(m:ℂ)*Complex.I*(Real.pi:ℂ)=
        (-(m:ℂ)*Complex.I*((-Real.pi:ℝ):ℂ)) + (-(m:ℂ)*(2*(Real.pi:ℂ)*Complex.I)):=by
      push_cast
      ring
    rw [he,Complex.exp_add,hperiod,mul_one,sub_self,zero_div]

theorem actual_angular_phase_set_integral (m:ℤ):
    (∫ θ in Ioo (-Real.pi) Real.pi,actualAngularPhase m θ) =
      if m=0 then (2*(Real.pi:ℂ)) else (0:ℂ) :=by
  have h:=actual_angular_phase_interval_integral m
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo] at h
  exact h

theorem actual_angular_orthogonality (m n:ℤ):
    (∫ θ in Ioo (-Real.pi) Real.pi,
      (starRingEnd ℂ) (actualAngularPhase m θ)*actualAngularPhase n θ) =
      if m=n then (2*(Real.pi:ℂ)) else (0:ℂ) :=by
  simp_rw [actual_angular_phase_conj_mul]
  rw [actual_angular_phase_set_integral]
  simp [sub_eq_zero,eq_comm]

def actualAnnulus (l u:ℝ):Set ℂ := {z | ‖z‖∈Ioo l u}
def actualPlaneMode (m:ℤ) (U:ℝ→ℂ) (z:ℂ):ℂ :=
  U ‖z‖ * actualAngularPhase m (Complex.arg z)

theorem actual_annulus_measurable (l u:ℝ):MeasurableSet (actualAnnulus l u):=
  measurableSet_Ioo.preimage continuous_norm.measurable

theorem actual_polar_mode (m:ℤ) (U:ℝ→ℂ) (p:ℝ×ℝ)
    (hp:p∈Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi):
    actualPlaneMode m U (Complex.polarCoord.symm p) =
      U p.1 * actualAngularPhase m p.2 :=by
  have ht:p∈Complex.polarCoord.target :=by rwa [Complex.polarCoord_target]
  have h:=Complex.polarCoord.right_inv ht
  rw [Complex.polarCoord_apply] at h
  unfold actualPlaneMode
  rw [show ‖Complex.polarCoord.symm p‖=p.1 from congrArg Prod.fst h,
      show Complex.arg (Complex.polarCoord.symm p)=p.2 from congrArg Prod.snd h]

theorem actual_plane_cross_integral (l u:ℝ) (hl:0≤l) (m n:ℤ) (U V:ℝ→ℂ):
    (∫ z in actualAnnulus l u,
      (starRingEnd ℂ) (actualPlaneMode m U z)*actualPlaneMode n V z) =
    (∫ r in Ioo l u,(r:ℂ)*(starRingEnd ℂ) (U r)*V r) *
      (if m=n then (2*(Real.pi:ℂ)) else (0:ℂ)) :=by
  rw [←MeasureTheory.integral_indicator (actual_annulus_measurable l u)]
  rw [←Complex.integral_comp_polarCoord_symm]
  change (∫ p in Complex.polarCoord.target,
      p.1 • (actualAnnulus l u).indicator
        (fun z=>(starRingEnd ℂ) (actualPlaneMode m U z)*actualPlaneMode n V z)
        (Complex.polarCoord.symm p)) = _
  rw [Complex.polarCoord_target]
  have hEq:EqOn
      (fun p:ℝ×ℝ=>p.1 • (actualAnnulus l u).indicator
        (fun z=>(starRingEnd ℂ) (actualPlaneMode m U z)*actualPlaneMode n V z)
        (Complex.polarCoord.symm p))
      (fun p:ℝ×ℝ=>(Ioo l u).indicator
        (fun r:ℝ=>(r:ℂ)*(starRingEnd ℂ) (U r)*V r) p.1 *
        actualAngularPhase (n-m) p.2)
      (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :=by
    intro p hp
    change p.1 • (actualAnnulus l u).indicator
      (fun z=>(starRingEnd ℂ) (actualPlaneMode m U z)*actualPlaneMode n V z)
      (Complex.polarCoord.symm p) =
      (Ioo l u).indicator (fun r:ℝ=>(r:ℂ)*(starRingEnd ℂ) (U r)*V r) p.1 *
        actualAngularPhase (n-m) p.2
    have hn:‖Complex.polarCoord.symm p‖=p.1:=by
      rw [Complex.norm_polarCoord_symm,abs_of_pos hp.1]
    have hmem:Complex.polarCoord.symm p∈actualAnnulus l u ↔ p.1∈Ioo l u:=by
      change ‖Complex.polarCoord.symm p‖∈Ioo l u ↔ _
      rw [hn]
    by_cases hh:p.1∈Ioo l u
    · rw [Set.indicator_of_mem (hmem.mpr hh),Set.indicator_of_mem hh,
        actual_polar_mode m U p hp,actual_polar_mode n V p hp]
      simp only [map_mul,Complex.real_smul]
      calc
        (p.1:ℂ)*((starRingEnd ℂ) (U p.1)*(starRingEnd ℂ) (actualAngularPhase m p.2)*
          (V p.1*actualAngularPhase n p.2)) =
          ((p.1:ℂ)*(starRingEnd ℂ) (U p.1)*V p.1)*
          ((starRingEnd ℂ) (actualAngularPhase m p.2)*actualAngularPhase n p.2):=by ring
        _=_:=by rw [actual_angular_phase_conj_mul]
    · rw [Set.indicator_of_notMem (fun hz=>hh (hmem.mp hz)),Set.indicator_of_notMem hh]
      simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hEq]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      (Ioo l u).indicator (fun r:ℝ=>(r:ℂ)*(starRingEnd ℂ) (U r)*V r) p.1 *
        actualAngularPhase (n-m) p.2 ∂((volume:Measure ℝ).prod (volume:Measure ℝ))) = _
  rw [MeasureTheory.setIntegral_prod_mul
    ((Ioo l u).indicator (fun r:ℝ=>(r:ℂ)*(starRingEnd ℂ) (U r)*V r))
    (actualAngularPhase (n-m)) (Ioi (0:ℝ)) (Ioo (-Real.pi) Real.pi),
    setIntegral_indicator measurableSet_Ioo]
  have hi:Ioi (0:ℝ) ∩ Ioo l u=Ioo l u:=by
    ext r
    constructor
    · exact fun hr=>hr.2
    · exact fun hr=>⟨hl.trans_lt hr.1,hr⟩
  rw [hi,actual_angular_phase_set_integral]
  simp [sub_eq_zero,eq_comm]

theorem actual_plane_orthogonal (l u:ℝ) (hl:0≤l) (m n:ℤ) (hmn:m≠n) (U V:ℝ→ℂ):
    (∫ z in actualAnnulus l u,
      (starRingEnd ℂ) (actualPlaneMode m U z)*actualPlaneMode n V z)=0 :=by
  rw [actual_plane_cross_integral l u hl m n U V,if_neg hmn,mul_zero]

#print axioms BaurAnnulus.actual_angular_phase_norm
#print axioms BaurAnnulus.actual_angular_phase_derivative
#print axioms BaurAnnulus.actual_angular_phase_conj_mul
#print axioms BaurAnnulus.actual_angular_phase_interval_integral
#print axioms BaurAnnulus.actual_angular_phase_set_integral
#print axioms BaurAnnulus.actual_angular_orthogonality
#print axioms BaurAnnulus.actual_annulus_measurable
#print axioms BaurAnnulus.actual_polar_mode
#print axioms BaurAnnulus.actual_plane_cross_integral
#print axioms BaurAnnulus.actual_plane_orthogonal
end BaurAnnulus

