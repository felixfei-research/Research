import ASEPFiniteRangeReflectedPairLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 12000000

def asepFiniteRangeKernelWeight (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (f:ActualPalmConfig→ℝ≥0∞) (η:ActualPalmConfig):ℝ≥0∞:=
  ∫⁻ξ,f ξ ∂asepFiniteRangeEnvironmentKernel D p hp t ht η

theorem asepFiniteRangeKernelWeightMeasurable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (f:ActualPalmConfig→ℝ≥0∞) (hf:Measurable f):
    Measurable (asepFiniteRangeKernelWeight D ρ hρ hρ1 p hp t ht f):=
  hf.lintegral_kernel

theorem asepFiniteRangeReflectedWeightPair (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (t:ℝ) (ht:0≤t) (f g:ActualPalmConfig→ℝ≥0∞) (hf:Measurable f) (hg:Measurable g):
    (∫⁻η,f η*asepFiniteRangeKernelWeight D ρ hρ hρ1 p hp t ht g η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=
    (∫⁻η,g η*asepFiniteRangeKernelWeight D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _) t ht f η ∂actualPalmBernoulliMeasure ρ hρ hρ1):=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  let K:=asepFiniteRangeEnvironmentKernel D p hp t ht
  let R:=asepFiniteRangeEnvironmentKernel D (fun z=>p (-z)) (fun z=>hp _) t ht
  have hmeas:Measurable (fun z:ActualPalmConfig×ActualPalmConfig=>g z.1*f z.2):=(hg.comp measurable_fst).mul (hf.comp measurable_snd)
  have H:=congrArg (fun m:Measure (ActualPalmConfig×ActualPalmConfig)=>∫⁻z,g z.1*f z.2 ∂m)
    (asepFiniteRangeKernelReflectedPairLaw D hD hSym ρ hρ hρ1 p hp hpos t ht)
  change (∫⁻z,g z.1*f z.2 ∂Measure.map Prod.swap (μ.compProd K))=(∫⁻z,g z.1*f z.2 ∂μ.compProd R) at H
  rw [lintegral_map hmeas measurable_swap] at H
  change (∫⁻z:ActualPalmConfig×ActualPalmConfig,g z.2*f z.1 ∂μ.compProd K)=(∫⁻z:ActualPalmConfig×ActualPalmConfig,g z.1*f z.2 ∂μ.compProd R) at H
  have hmeas2:Measurable (fun z:ActualPalmConfig×ActualPalmConfig=>g z.2*f z.1):=(hg.comp measurable_snd).mul (hf.comp measurable_fst)
  rw [Measure.lintegral_compProd hmeas2,Measure.lintegral_compProd hmeas] at H
  change (∫⁻η,∫⁻ξ,g ξ*f η ∂K η ∂μ)=(∫⁻η,∫⁻ξ,g η*f ξ ∂R η ∂μ) at H
  simp_rw [lintegral_mul_const _ hg,lintegral_const_mul _ hf] at H
  change (∫⁻η,f η*∫⁻ξ,g ξ ∂K η ∂μ)=(∫⁻η,g η*∫⁻ξ,f ξ ∂R η ∂μ)
  simpa only [mul_comm] using H

#print axioms asepFiniteRangeKernelWeightMeasurable
#print axioms asepFiniteRangeReflectedWeightPair
end
end ASEPTwoPin
