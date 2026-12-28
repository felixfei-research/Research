import LuRowlettActualAnnularPolarMeasure
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

def annularMean (F:ℂ→ℝ):ℝ := (∫ w in annulus,F w)/annulusMeasure.real univ

/-- The actual mean-zero Poincaré inequality on the complex annulus,
proved by the genuine polar chart, rectangular FTC variance and the fact
that the actual annular mean minimizes squared distance to constants.
No zero boundary condition is required. -/
theorem actualAnnularMeanPoincare (F:ℂ→ℝ)
    (hF:ContinuousOn F closedAnnulus)
    (hFd:∀ w∈closedAnnulus,DifferentiableAt ℝ F w)
    (hFc:ContinuousOn (fderiv ℝ F) closedAnnulus):
    (∫ w in annulus,‖F w-annularMean F‖^2)≤
      (4+64*Real.pi^2)*(∫ w in annulus,‖complexPartial F 1 w‖^2+‖complexPartial F Complex.I w‖^2) := by
  let f:=actualPolarPullback F
  let dx:=actualPolarGradR F
  let dy:=actualPolarGradTheta F
  let ρ:=polarAnnulusRectangleMeasure
  let k:ℝ:=(∫ p,f p ∂ρ)/(2*Real.pi)
  have hf:=actualPolarPullbackContinuous F hF
  have hdx:ContinuousOn dx closedPolarRectangle:=(actualPolarGradientContinuous F hFc).1
  have hdy:ContinuousOn dy closedPolarRectangle:=(actualPolarGradientContinuous F hFc).2
  have hRect:=actualRectanglePoincare f dx dy 1 2 (-Real.pi) Real.pi (by norm_num)
    (by linarith [Real.pi_pos]) hf hdx hdy
    (fun x hx y hy=>actualPolarPullbackDerivR F x y (hFd _ (polarPointClosedAnnulus (x,y) ⟨hx,hy⟩)))
    (fun x hx y hy=>actualPolarPullbackDerivTheta F x y (hFd _ (polarPointClosedAnnulus (x,y) ⟨hx,hy⟩)))
  change (∫ p,‖f p-(∫ q,f q ∂ρ)/((2-1)*(Real.pi-(-Real.pi)))‖^2 ∂ρ)≤
      2*(2-1)^2*(∫ p,‖dx p‖^2 ∂ρ)+2*(Real.pi-(-Real.pi))^2*(∫ p,‖dy p‖^2 ∂ρ) at hRect
  rw [show (2-1:ℝ)=1 by norm_num,show Real.pi-(-Real.pi)=2*Real.pi by ring,one_mul,one_pow,mul_one] at hRect
  let D:=fun w=>‖complexPartial F 1 w‖^2+‖complexPartial F Complex.I w‖^2
  have hDx:ContinuousOn (complexPartial F 1) closedAnnulus:=hFc.clm_apply continuousOn_const
  have hDy:ContinuousOn (complexPartial F Complex.I) closedAnnulus:=hFc.clm_apply continuousOn_const
  have hD:ContinuousOn D closedAnnulus:=(hDx.norm.pow 2).add (hDy.norm.pow 2)
  have hDrect:ContinuousOn (actualPolarPullback D) closedPolarRectangle:=actualPolarPullbackContinuous D hD
  have hDrectI:Integrable (actualPolarPullback D) ρ:=by
    rw [show ρ=(volume:Measure (ℝ×ℝ)).restrict (Ioo (1:ℝ) 2×ˢ Ioo (-Real.pi) Real.pi) from Measure.prod_restrict _ _]
    change IntegrableOn (actualPolarPullback D) (Ioo (1:ℝ) 2×ˢ Ioo (-Real.pi) Real.pi) volume
    exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hDrect).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hDX:Integrable (fun p=>‖dx p‖^2) ρ:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using (continuousRectangleMemLp dx 1 2 (-Real.pi) Real.pi hdx).integrable_norm_rpow (by norm_num) (by norm_num)
  have hDY:Integrable (fun p=>‖dy p‖^2) ρ:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using (continuousRectangleMemLp dy 1 2 (-Real.pi) Real.pi hdy).integrable_norm_rpow (by norm_num) (by norm_num)
  have hD0:∀ᵐ p∂ρ,0≤actualPolarPullback D p:=Eventually.of_forall (fun p=>add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hrectx:(∫ p,‖dx p‖^2 ∂ρ)≤∫ p,actualPolarPullback D p ∂ρ:=by
    apply integral_mono_ae hDX hDrectI
    filter_upwards [polarRectangleAE] with p hp
    exact (actualPolarGradientBound F p.1 p.2 ⟨hp.1.1.le,hp.1.2.le⟩).1
  have hrecty:(∫ p,‖dy p‖^2 ∂ρ)≤4*(∫ p,actualPolarPullback D p ∂ρ):=by
    rw [←integral_const_mul]
    apply integral_mono_ae hDY (hDrectI.const_mul _)
    filter_upwards [polarRectangleAE] with p hp
    exact (actualPolarGradientBound F p.1 p.2 ⟨hp.1.1.le,hp.1.2.le⟩).2
  have hAnnD:(∫ p,actualPolarPullback D p ∂ρ)≤∫ w in annulus,D w:=by
    rw [actualAnnularPolarIntegral D]
    exact (polarIntegralWeightBounds _ hDrectI hD0).2.1
  have hFRect:MemLp f 2 ρ:=continuousRectangleMemLp f 1 2 (-Real.pi) Real.pi hf
  letI:IsFiniteMeasure ρ:=by unfold ρ polarAnnulusRectangleMeasure rectangleMeasure;infer_instance
  have hL:Integrable (fun p=>‖f p-k‖^2) ρ:=by
    simpa [ENNReal.toReal_ofNat,Real.rpow_two] using (hFRect.sub (memLp_const k)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hfAnn:MemLp F 2 annulusMeasure:=continuousAnnularMemLp F hF
  letI:IsFiniteMeasure annulusMeasure:=⟨by rw [show annulusMeasure=volume.restrict annulus from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter];exact annulusFinite.lt_top⟩
  have hMin:=actualMeanSquareMinimal annulusMeasure F hfAnn actualAnnularMeasurePositive k
  change (∫ w in annulus,‖F w-annularMean F‖^2)≤(∫ w in annulus,‖F w-k‖^2) at hMin
  have hWeighted:(∫ w in annulus,‖F w-k‖^2)≤2*(∫ p,‖f p-k‖^2 ∂ρ):=by
    rw [actualAnnularPolarIntegral]
    exact (polarIntegralWeightBounds _ hL (Eventually.of_forall fun _=>sq_nonneg _)).2.2
  have hh:(∫ p,‖f p-k‖^2 ∂ρ)≤2*(∫ p,‖dx p‖^2 ∂ρ)+2*(2*Real.pi)^2*(∫ p,‖dy p‖^2 ∂ρ):=hRect
  calc
    _≤_:=hMin
    _≤_:=hWeighted
    _≤2*(2*(∫ p,‖dx p‖^2 ∂ρ)+2*(2*Real.pi)^2*(∫ p,‖dy p‖^2 ∂ρ)):=mul_le_mul_of_nonneg_left hh (by norm_num)
    _≤2*(2*(∫ w in annulus,D w)+2*(2*Real.pi)^2*(4*(∫ w in annulus,D w))):=by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hrectx.trans hAnnD) (by norm_num))
        (mul_le_mul_of_nonneg_left (hrecty.trans (mul_le_mul_of_nonneg_left hAnnD (by norm_num))) (by positivity))) (by norm_num)
    _=_:=by unfold D;ring

#print axioms actualAnnularMeanPoincare
end
end LuRowlettLogPotential
