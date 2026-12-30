import ASEP1DGapGeneratorEventual
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem actualAmbientOrderEnv_twoSidedAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,labTwoSided (actualAmbientOrderEnvAdapted S t a):=by
  filter_upwards [actualEnvInfiniteAllTime S hS ρ hρ hρ1 p hp,actualAmbientOrderEnvAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha he
  intro t
  rw [he t]
  exact ⟨orderReroot_unboundedRight _ _ (ha t).1 (ha t).2,orderReroot_unboundedLeft _ _ (ha t).1 (ha t).2⟩
theorem ambientGapCylinder_clampMean_tendsto (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F) (hM:Measurable F) (C:ℝ) (hC:∀g,|F g|≤C)
    (t:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))):
    Tendsto (fun N:ℕ=>∫a in B,F (gapSequence (orderClamp N (actualAmbientOrderEnvAdapted S t a))) ∂pathLaw S ρ hρ hρ1 p hp)
      atTop (𝓝 (∫a in B,F (gapSequence (actualAmbientOrderEnvAdapted S t a)) ∂pathLaw S ρ hρ hρ1 p hp)):=by
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  have hm:Measurable (actualAmbientOrderEnvAdapted S t):=(actualAmbientOrderEnvAdapted_measurable S t).mono (asepFiniteRangeMarkedNaturalPastLE _ t) le_rfl
  apply tendsto_integral_of_dominated_convergence (fun _=>C)
  · intro N
    exact (hM.comp (gapSequence_measurable.comp ((orderClamp_measurable N).comp hm))).stronglyMeasurable.aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact Eventually.of_forall fun a=>by rw [Real.norm_eq_abs];exact hC _
  · apply ae_restrict_of_ae
    filter_upwards [actualAmbientOrderEnv_twoSidedAE S hS ρ hρ hρ1 p hp] with a ha
    exact tendsto_const_nhds.congr' ((gapCylinderClamp_eventual V F hF _ (ha t)).mono fun _ h=>h.symm)
#print axioms actualAmbientOrderEnv_twoSidedAE
#print axioms ambientGapCylinder_clampMean_tendsto
end
end ASEP1D
