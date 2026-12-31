import BaurCircleParseval
import Mathlib.Analysis.Calculus.ParametricIntegral
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENNReal
namespace BaurAnnulus
set_option maxHeartbeats 1200000

theorem baur_circle_integrable {f:ℝ→ℂ} (hf:Continuous f) : Integrable f baurCircleMeasure :=
  ((hf.intervalIntegrable (-Real.pi) Real.pi).1)

theorem baur_circle_coeff_interval (f:ℝ→ℂ) (m:ℤ):
    baurCircleCoeff f m=(1/(2*Real.pi):ℝ) • ∫ θ in -Real.pi..Real.pi,actualAngularPhase (-m) θ*f θ := by
  rw [baurCircleCoeff,intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  rfl

theorem baur_circle_coeff_add {f g:ℝ→ℂ} (hf:Continuous f) (hg:Continuous g) (m:ℤ):
    baurCircleCoeff (f+g) m=baurCircleCoeff f m+baurCircleCoeff g m := by
  have hp : Continuous (actualAngularPhase (-m)) := continuous_iff_continuousAt.mpr
    fun x=>(actual_angular_phase_derivative (-m) x).continuousAt
  unfold baurCircleCoeff
  simp only [Pi.add_apply,mul_add]
  rw [integral_add (baur_circle_integrable (hp.mul hf)) (baur_circle_integrable (hp.mul hg)),smul_add]

theorem baur_circle_coeff_mul_const {f:ℝ→ℂ} (c:ℂ) (m:ℤ):
    baurCircleCoeff (fun θ=>c*f θ) m=c*baurCircleCoeff f m := by
  unfold baurCircleCoeff
  have E : (fun θ=>actualAngularPhase (-m) θ*(c*f θ))=fun θ=>c*(actualAngularPhase (-m) θ*f θ) := by
    funext θ;ring
  rw [E,MeasureTheory.integral_const_mul]
  simp only [Complex.real_smul]
  ring

theorem baur_circle_coeff_zero (m:ℤ):baurCircleCoeff 0 m=0 := by
  simp [baurCircleCoeff]

theorem baur_circle_coeff_derivative_angle (f df:ℝ→ℂ) (m:ℤ)
    (hf:∀ θ,HasDerivAt f (df θ) θ) (hdf:Continuous df)
    (hperiod:f Real.pi=f (-Real.pi)):
    baurCircleCoeff df m= -(m:ℂ)*Complex.I*baurCircleCoeff f m := by
  let p:=actualAngularPhase (-m)
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun θ=>(actual_angular_phase_derivative (-m) θ).continuousAt
  have hF : Continuous f := continuous_iff_continuousAt.mpr fun θ=>(hf θ).continuousAt
  have hdp (θ:ℝ):HasDerivAt p ((m:ℂ)*Complex.I*p θ) θ := by simpa [p,Int.cast_neg] using actual_angular_phase_derivative (-m) θ
  have hI : IntervalIntegrable (fun θ=>p θ*df θ) volume (-Real.pi) Real.pi := (hp.mul hdf).intervalIntegrable _ _
  have hJ : IntervalIntegrable (fun θ=>(m:ℂ)*Complex.I*(p θ*f θ)) volume (-Real.pi) Real.pi :=
    (continuous_const.mul (hp.mul hF)).intervalIntegrable _ _
  have hd (θ:ℝ) (_:θ∈uIcc (-Real.pi) Real.pi):
      HasDerivAt (fun θ=>p θ*f θ) ((m:ℂ)*Complex.I*(p θ*f θ)+p θ*df θ) θ := by
    convert (hdp θ).mul (hf θ) using 1
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hJ.add hI)
  rw [intervalIntegral.integral_add hJ hI,intervalIntegral.integral_const_mul] at H
  have hpEnd : p Real.pi=p (-Real.pi) := by
    unfold p actualAngularPhase
    have E : -((-m:ℤ):ℂ)*Complex.I*(Real.pi:ℂ)=
        -((-m:ℤ):ℂ)*Complex.I*((-Real.pi:ℝ):ℂ)+(m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by push_cast;ring
    rw [E,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [hpEnd,hperiod,sub_self] at H
  rw [baur_circle_coeff_interval,baur_circle_coeff_interval]
  change (1/(2*Real.pi):ℝ) • (∫ θ in -Real.pi..Real.pi,p θ*df θ) =
    -(m:ℂ)*Complex.I*((1/(2*Real.pi):ℝ) • ∫ θ in -Real.pi..Real.pi,p θ*f θ)
  simp only [Complex.real_smul]
  have E : (∫ θ in -Real.pi..Real.pi,p θ*df θ) = -((m:ℂ)*Complex.I*(∫ θ in -Real.pi..Real.pi,p θ*f θ)) := by
    exact eq_neg_of_add_eq_zero_right H
  rw [E]
  ring

theorem baur_circle_coeff_parameter_derivative (F D:ℝ→ℝ→ℂ) (m:ℤ)
    (hF:Continuous (fun q:ℝ×ℝ=>F q.1 q.2)) (hD:Continuous (fun q:ℝ×ℝ=>D q.1 q.2))
    (hd:∀ r θ,HasDerivAt (fun s=>F s θ) (D r θ) r) (r:ℝ):
    HasDerivAt (fun s=>baurCircleCoeff (F s) m) (baurCircleCoeff (D r) m) r := by
  let p:=actualAngularPhase (-m)
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun θ=>(actual_angular_phase_derivative (-m) θ).continuousAt
  have hFc (s:ℝ):Continuous (F s) := hF.comp (continuous_const.prodMk continuous_id)
  have hDc (s:ℝ):Continuous (D s) := hD.comp (continuous_const.prodMk continuous_id)
  let R:=Icc (r-1) (r+1) ×ˢ Icc (-Real.pi) Real.pi
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact R).bddAbove_image hD.norm.continuousOn
  let K:=max C 0
  have hK : 0≤K := le_max_right _ _
  have hInt : Integrable (fun _ :ℝ=>K) baurCircleMeasure := ((continuous_const : Continuous (fun _ : ℝ=>K)).intervalIntegrable (-Real.pi) Real.pi).1
  have hbound : ∀ᵐ θ ∂baurCircleMeasure,∀ s∈Metric.ball r 1,‖p θ*D s θ‖≤K := by
    unfold baurCircleMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    intro s hs
    rw [norm_mul,actual_angular_phase_norm,one_mul]
    rw [Metric.mem_ball,Real.dist_eq] at hs
    have hR : (s,θ)∈R := ⟨⟨by linarith [(abs_lt.mp hs).1],by linarith [(abs_lt.mp hs).2]⟩,Ioc_subset_Icc_self hθ⟩
    exact (hC (mem_image_of_mem _ hR)).trans (le_max_left _ _)
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=baurCircleMeasure)
    (F:=fun s θ=>p θ*F s θ) (F':=fun s θ=>p θ*D s θ) (x₀:=r) (ε:=1) (bound:=fun _=>K)
    (by norm_num)
    (Eventually.of_forall fun s=>(hp.mul (hFc s)).aestronglyMeasurable)
    (baur_circle_integrable (hp.mul (hFc r))) (hp.mul (hDc r) |>.aestronglyMeasurable)
    hbound hInt (Eventually.of_forall fun θ s _=>(hd s θ).const_mul (p θ))).2
  have h := H.const_smul (1/(2*Real.pi):ℝ)
  exact h

#print axioms baur_circle_coeff_add
#print axioms baur_circle_coeff_mul_const
#print axioms baur_circle_coeff_derivative_angle
#print axioms baur_circle_coeff_parameter_derivative
end BaurAnnulus
