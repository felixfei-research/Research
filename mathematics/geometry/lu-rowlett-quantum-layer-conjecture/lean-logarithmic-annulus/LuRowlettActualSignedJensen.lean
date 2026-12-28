import LuRowlettActualSignedPotential
open Set Real MeasureTheory ENNReal Filter
noncomputable section
namespace LuRowlettLogPotential

local instance (ν:SignedMeasure ℂ) : IsFiniteMeasure ν.totalVariation := by unfold SignedMeasure.totalVariation; infer_instance

theorem annulusFinite : volume annulus≠⊤ := by
  have h:annulus⊆Metric.closedBall (0:ℂ) 2:=fun w hw=>by simpa [Metric.mem_closedBall,dist_zero_right] using hw.2.le
  exact ne_of_lt (measure_lt_top_of_subset h (isCompact_closedBall (0:ℂ) 2).measure_lt_top.ne)

theorem annulusMeasureBound : annulusMeasure.real univ≤kernelIntegralBound := by
  have h0: (0:ℂ)∈etaBall:=by simp [etaBall,Metric.mem_closedBall]
  have h := nearKernelExpIntegralBound 0 le_rfl (by norm_num) 0 h0
  simpa [annulusMeasure,integral_const,smul_eq_mul] using h

def normalizedVariation (ν:SignedMeasure ℂ) : Measure ℂ := (ν.totalVariation univ)⁻¹ • ν.totalVariation

theorem normalizedVariationProbability (ν:SignedMeasure ℂ) (hν:0<variationMass ν) :
    IsProbabilityMeasure (normalizedVariation ν) := by
  have h0:ν.totalVariation univ≠0:=by
    intro h
    simp [variationMass,measureReal_def,h] at hν
  refine ⟨?_⟩
  unfold normalizedVariation
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]

theorem normalizedVariationSupport (ν:SignedMeasure ℂ)
    (hν:∀ᵐ η ∂ν.totalVariation,η∈etaBall) :
    ∀ᵐ η ∂normalizedVariation ν,η∈etaBall :=
  Measure.ae_smul_measure hν _

theorem nearKernelExpProbIntegralBound (ρ:Measure ℂ) [IsProbabilityMeasure ρ]
    (hρ:∀ᵐ η ∂ρ,η∈etaBall) (α:ℝ) (hα:0≤α) (hα1:α≤1) :
    (∫ w,∫ η,Real.exp (α*|nearKernel w η|) ∂ρ ∂annulusMeasure)≤kernelIntegralBound := by
  have hi:=nearKernelExpProdIntegrable ρ hρ α hα hα1
  rw [←integral_prod _ hi,integral_prod_symm _ hi]
  have h := integral_mono_ae hi.integral_prod_right (integrable_const (μ:=ρ) kernelIntegralBound) (show ∀ᵐ η ∂ρ, _ from by
    filter_upwards [hρ] with η hη
    exact nearKernelExpIntegralBound α hα hα1 η hη)
  exact h.trans_eq (by rw [integral_const,measureReal_def,IsProbabilityMeasure.measure_univ,ENNReal.toReal_one,one_smul])

theorem zeroVariationMeasure (ν:SignedMeasure ℂ) (hν:variationMass ν=0) : ν.totalVariation=0 := by
  unfold variationMass at hν
  rw [measureReal_def] at hν
  exact Measure.measure_univ_eq_zero.mp ((ENNReal.toReal_eq_zero_iff _).mp hν |>.resolve_right (measure_ne_top _ _))

theorem signedKernelExpUniform (ν:SignedMeasure ℂ)
    (hν:∀ᵐ η ∂ν.totalVariation,η∈etaBall) (Q:ℝ) (hQ:0≤Q)
    (hsmall:Q*variationMass ν≤1) :
    IntegrableOn (fun w=>Real.exp (Q*|signedKernelPotential ν w|)) annulus volume ∧
    (∫ w in annulus,Real.exp (Q*|signedKernelPotential ν w|))≤kernelIntegralBound := by
  by_cases hz:variationMass ν=0
  · have hzero:=zeroVariationMeasure ν hz
    have he:∀ᵐ w ∂annulusMeasure, Real.exp (Q*|signedKernelPotential ν w|)=1 := by
      filter_upwards [signedPotentialAbsBoundAE ν hν] with w hw
      rw [hzero,integral_zero_measure] at hw
      have habs:|signedKernelPotential ν w|=0:=le_antisymm hw (abs_nonneg _)
      simp [habs]
    have hone:IntegrableOn (fun _:ℂ=>(1:ℝ)) annulus volume:=integrableOn_const annulusFinite
    refine ⟨hone.congr ?_,?_⟩
    · filter_upwards [he] with w hw; exact hw.symm
    · have h := integral_congr_ae (show (fun w=>Real.exp (Q*|signedKernelPotential ν w|))=ᵐ[annulusMeasure] (fun _=>1) from he)
      change (∫ w,Real.exp (Q*|signedKernelPotential ν w|) ∂annulusMeasure)≤_
      rw [h,integral_const,smul_eq_mul,mul_one]
      exact annulusMeasureBound
  · have hm:0<variationMass ν:=lt_of_le_of_ne (variationMassNonneg ν) (Ne.symm hz)
    let ρ:=normalizedVariation ν
    let α:=Q*variationMass ν
    letI : IsProbabilityMeasure ρ:=normalizedVariationProbability ν hm
    have hρ:∀ᵐ η ∂ρ,η∈etaBall:=normalizedVariationSupport ν hν
    have hα:0≤α:=mul_nonneg hQ hm.le
    have hα1:α≤1:=hsmall
    have hi:=nearKernelProdIntegrable ρ hρ
    have hj:=nearKernelExpProdIntegrable ρ hρ α hα hα1
    let f:=fun w=>Real.exp (Q*|signedKernelPotential ν w|)
    let g:=fun w=>∫ η,Real.exp (α*|nearKernel w η|) ∂ρ
    have hgi:Integrable g annulusMeasure:=hj.integral_prod_left
    have hbound:∀ᵐ w∂annulusMeasure,f w≤g w := by
      filter_upwards [signedPotentialAbsBoundAE ν hν,hi.prod_right_ae,hj.prod_right_ae] with w hW hwi hwj
      have hfi:Integrable (fun η=>α*|nearKernel w η|) ρ:=hwi.abs.const_mul α
      have hJ := convexOn_exp.map_integral_le (μ:=ρ) Real.continuous_exp.continuousOn isClosed_univ
        (Filter.Eventually.of_forall (fun _=>Set.mem_univ _)) hfi hwj
      have hnorm:(∫ η,α*|nearKernel w η| ∂ρ)=Q*(∫ η,|nearKernel w η| ∂ν.totalVariation) := by
        unfold ρ normalizedVariation α variationMass
        rw [measureReal_def]
        rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,integral_const_mul]
        have hne:(ν.totalVariation univ).toReal≠0:=hm.ne'
        field_simp [hne]
      change Real.exp (∫ η,α*|nearKernel w η| ∂ρ)≤g w at hJ
      rw [hnorm] at hJ
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hW hQ)).trans hJ
    have hfm:AEStronglyMeasurable f annulusMeasure := by
      exact Real.continuous_exp.comp_aestronglyMeasurable (aestronglyMeasurable_const.mul ((signedKernelPotentialIntegrable ν hν).abs.aestronglyMeasurable))
    have hfi:Integrable f annulusMeasure:=hgi.mono' hfm (hbound.mono (fun w hw=>by simpa [Real.norm_eq_abs,f,abs_of_nonneg (Real.exp_pos _).le] using hw))
    exact ⟨hfi,(integral_mono_ae hfi hgi hbound).trans (nearKernelExpProbIntegralBound ρ hρ α hα hα1)⟩

#print axioms normalizedVariationProbability
#print axioms signedKernelExpUniform
end LuRowlettLogPotential
