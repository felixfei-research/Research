import ASEPActualPalmWholeCompletedUniformSquaredCutoff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)):=⟨by norm_num⟩
local instance (priority:=10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance
set_option maxHeartbeats 3000000

theorem actualParentDriftRadiusLogBound (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (z:FreeTupleTorus n):
    |parentDriftMultiplier ρ v z| * |parentRadiusLog z|≤
      (|ρ| *∑j:Fin 2,|v j|)*(8+((n+1:ℕ):ℝ)):=by
  let R:=physicalMomentumRadius (freeTotalMomentum z)
  let D:=|ρ| *∑j:Fin 2,|v j|
  have hD:0≤D:=by unfold D;positivity
  have hR:0≤R:=Real.sqrt_nonneg _
  have hR8:R≤8:=actualPhysicalRadius_le_eight _
  have h:=parentDriftMultiplier_radius n ρ v z
  change |parentDriftMultiplier ρ v z|≤D*R at h
  by_cases hr:R=0
  · rw [hr,mul_zero] at h
    have hz:parentDriftMultiplier ρ v z=0:=abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    rw [hz,abs_zero,zero_mul]
    positivity
  · have hr0:0<R:=lt_of_le_of_ne hR (Ne.symm hr)
    have ha:0≤((n+1:ℕ):ℝ)/R:=by positivity
    have hpos:0<2+((n+1:ℕ):ℝ)/R:=by positivity
    have hlog:0≤parentRadiusLog z:=Real.log_nonneg (by change 1≤2+((n+1:ℕ):ℝ)/R;linarith)
    rw [abs_of_nonneg hlog]
    apply (mul_le_mul_of_nonneg_right h hlog).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hD
    have H:Real.log (2+((n+1:ℕ):ℝ)/R)≤1+((n+1:ℕ):ℝ)/R:=by linarith [Real.log_le_sub_one_of_pos hpos]
    change R*Real.log (2+((n+1:ℕ):ℝ)/R)≤_
    apply (mul_le_mul_of_nonneg_left H hR).trans
    rw [mul_add,mul_one,mul_div_cancel₀ _ hr]
    linarith

theorem actualDegreeDriftLogMassL2Bound (n:ℕ) (ρ:ℝ) (v:Fin 2→ℝ) (u:GlobalCloudL2):
    actualDegreeDriftLogMass n ρ v u≤
      ENNReal.ofReal (((|ρ| *∑j:Fin 2,|v j|)*(8+((n+1:ℕ):ℝ)))^2)*ENNReal.ofReal (‖u‖^2):=by
  let K:ℝ:=(|ρ| *∑j:Fin 2,|v j|)*(8+((n+1:ℕ):ℝ))
  have hK:0≤K:=by unfold K;positivity
  unfold actualDegreeDriftLogMass
  calc
    _≤∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (K^2)*ENNReal.ofReal (‖freeTupleSpectrum (actualFreeTupleSeq n u (actualReferenceVecL2 u)) z‖^2):=by
      apply lintegral_mono
      intro z
      dsimp only
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h:= (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK).2 (actualParentDriftRadiusLogBound n ρ v z)
      simpa only [mul_pow,sq_abs] using h
    _=ENNReal.ofReal (K^2)*homogeneousSqMass n u:=by
      have hm:AEMeasurable (fun z:FreeTupleTorus n=>ENNReal.ofReal (‖freeTupleSpectrum (actualFreeTupleSeq n u (actualReferenceVecL2 u)) z‖^2)) volume:=((Lp.memLp (freeTupleSpectrum (actualFreeTupleSeq n u (actualReferenceVecL2 u)))).aestronglyMeasurable.aemeasurable.norm.pow aemeasurable_const).ennreal_ofReal
      rw [lintegral_const_mul'' _ hm]
      rw [actualFreeSpectrumMass]
    _≤_:=mul_le_mul_left' (actualHomogeneousMassLeNorm n u) _

#print axioms actualParentDriftRadiusLogBound
#print axioms actualDegreeDriftLogMassL2Bound
end
end ASEPTwoPin
