import LuRowlettActualArcLengthLoop
open Set Filter Metric Real MeasureTheory ENNReal
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

def originalCirclePoint (r ρ t:ℝ):ℂ:=r • polarPoint ρ (2*Real.pi*t-Real.pi)

def physicalAngularSpeed {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A:ℂ→E) (r ρ θ:ℝ):ℝ:=‖fderiv ℝ A (r • polarPoint ρ θ) (r • ((ρ:ℂ)*angularUnit θ))‖

theorem angularUnitNorm (θ:ℝ):‖angularUnit θ‖=1:=by
  have h:angularUnit θ=Complex.I*radialUnit θ:=by
    unfold angularUnit radialUnit
    rw [mul_add,←mul_assoc,mul_comm Complex.I (Real.cos θ:ℂ),mul_comm Complex.I (Real.sin θ:ℂ)]
    rw [mul_assoc,Complex.I_mul_I]
    push_cast
    ring
  have hr:radialUnit θ=Complex.exp ((θ:ℂ)*Complex.I):=by
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    rfl
  rw [h,norm_mul,Complex.norm_I,one_mul,hr,Complex.norm_exp]
  simp [Complex.mul_re]

theorem originalCirclePointDeriv (r ρ t:ℝ):
    HasDerivAt (originalCirclePoint r ρ) ((2*Real.pi) • (r • ((ρ:ℂ)*angularUnit (2*Real.pi*t-Real.pi)))) t:=by
  have ht:HasDerivAt (fun t:ℝ=>2*Real.pi*t-Real.pi) (2*Real.pi) t:=by
    simpa using ((hasDerivAt_id t).const_mul (2*Real.pi)).sub_const Real.pi
  have he:HasDerivAt (fun t=>polarPoint ρ (2*Real.pi*t-Real.pi))
    ((2*Real.pi) • ((ρ:ℂ)*angularUnit (2*Real.pi*t-Real.pi))) t:=
      (polarPointDerivTheta ρ _).scomp t ht
  simpa only [originalCirclePoint,smul_comm r (2*Real.pi)] using he.const_smul r

theorem originalCirclePointWinding (r ρ t:ℝ):
    -originalCirclePoint r ρ t=(r*ρ:ℝ)*unitWindingCircle t:=by
  have he:radialUnit (2*Real.pi*t-Real.pi)= -unitWindingCircle t:=by
    unfold radialUnit unitWindingCircle
    rw [Complex.ofReal_cos,Complex.ofReal_sin,←Complex.exp_mul_I]
    push_cast
    rw [sub_mul,Complex.exp_sub,Complex.exp_pi_mul_I,div_neg,div_one]
  unfold originalCirclePoint
  rw [polarPointRadialUnit,he,Complex.real_smul]
  push_cast
  ring

theorem physicalAngularSpeedMetric {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A:ℂ→E) (r ρ s:ℝ) (hr:0<r) (hρ:0<ρ) (hs:0<s)
    (a:ℂ→ℝ) (v:ℂ→ℝ) (θ:ℝ)
    (ha:a (polarPoint ρ θ)=r^2*Real.exp (2*v (r • polarPoint ρ θ))/s^2)
    (hConf:∀ u,‖fderiv ℝ A (r • polarPoint ρ θ) u‖=Real.exp (v (r • polarPoint ρ θ))*‖u‖):
    physicalAngularSpeed A r ρ θ=s*(ρ*Real.sqrt (a (polarPoint ρ θ))) := by
  unfold physicalAngularSpeed
  rw [hConf,norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,angularUnitNorm,mul_one,ha]
  have he:r^2*Real.exp (2*v (r • polarPoint ρ θ))/s^2=(r*Real.exp (v (r • polarPoint ρ θ))/s)^2:=by
    rw [mul_comm 2,Real.exp_mul,Real.rpow_two]
    ring
  rw [he,Real.sqrt_sq (by positivity)]
  field_simp

theorem chartPhysicalCircleLengthExact {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A:ℂ→E) (μ:SignedMeasure ℂ) (h f:ℂ→ℝ) (γ r ρ:ℝ) (hr:0<r) (_hρ:0<ρ)
    (hc:ContinuousOn (physicalAngularSpeed A r ρ) (Icc (-Real.pi) Real.pi))
    (he:∀ θ∈Ioo (-Real.pi) Real.pi,physicalAngularSpeed A r ρ θ=
      scaleFactor μ h γ r*(ρ*Real.sqrt (unsmoothedNormalizedMetric μ h f γ r (polarPoint ρ θ)))):
    ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi,physicalAngularSpeed A r ρ θ)=
      physicalCircleLength μ h f γ r ρ:=by
  have hs:0<scaleFactor μ h γ r:=by unfold scaleFactor;positivity
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo]
  have hI:IntegrableOn (physicalAngularSpeed A r ρ) fullAngleSet volume:=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [show Ioo (-Real.pi) Real.pi=fullAngleSet by rfl,
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>norm_nonneg _))]
  unfold physicalCircleLength polarLoopLength
  rw [←lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet fullAngleSet from measurableSet_Ioo)] with θ hθ
  rw [he θ hθ,ENNReal.ofReal_mul hs.le]

theorem normalizedCircleArcLength (v:ℝ→ℝ):
    arcLength (fun t=>2*Real.pi*v (2*Real.pi*t-Real.pi)) 1=
      ∫ θ in (-Real.pi)..Real.pi,v θ := by
  unfold arcLength
  rw [intervalIntegral.integral_const_mul]
  have he:=intervalIntegral.integral_comp_mul_add (a:=0) (b:=1) (c:=2*Real.pi) v
    (by positivity : 2*Real.pi≠0) (-Real.pi)
  simp only [mul_zero,zero_add,mul_one] at he
  rw [show 2*Real.pi+-Real.pi=Real.pi by ring] at he
  simp only [smul_eq_mul] at he
  rw [show (fun t=>v (2*Real.pi*t-Real.pi))=(fun t=>v (2*Real.pi*t+-Real.pi)) by rfl,he]
  field_simp

#print axioms originalCirclePointDeriv
#print axioms originalCirclePointWinding
#print axioms physicalAngularSpeedMetric
#print axioms chartPhysicalCircleLengthExact
#print axioms normalizedCircleArcLength
end
end LuRowlettLogPotential
