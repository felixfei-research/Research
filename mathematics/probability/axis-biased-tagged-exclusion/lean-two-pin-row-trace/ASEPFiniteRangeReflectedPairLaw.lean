import ASEPActualPalmReflectedPairLaw
import ASEPFiniteRangeReflectedPairIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeKernelReflectedPairLaw (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (t:ℝ) (ht:0≤t):
    Measure.map Prod.swap ((actualPalmBernoulliMeasure ρ hρ hρ1).compProd (asepFiniteRangeEnvironmentKernel D p hp t ht))=
      (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (asepFiniteRangeEnvironmentKernel D (fun z=>p (-z)) (fun z=>hp _) t ht):=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  let K:=asepFiniteRangeEnvironmentKernel D p hp t ht
  let R:=asepFiniteRangeEnvironmentKernel D (fun z=>p (-z)) (fun z=>hp _) t ht
  change Measure.map Prod.swap (μ.compProd K)=μ.compProd R
  haveI:IsProbabilityMeasure (μ.compProd K):=inferInstance
  haveI:IsProbabilityMeasure (μ.compProd R):=inferInstance
  haveI:IsProbabilityMeasure (Measure.map Prod.swap (μ.compProd K)):=⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply actualPalmFiniteCylinderPairMeasureExt
  intro s v hs hv
  rw [Measure.map_apply measurable_swap ((actualPalmCylinderSetMeasurable hs).prod (actualPalmCylinderSetMeasurable hv))]
  rw [show Prod.swap ⁻¹' (s×ˢv)=v×ˢs from by ext z; simp [and_comm]]
  let F:=actualPalmCylinderIndicator v hv
  let G:=actualPalmCylinderIndicator s hs
  have hF:∀η,(F.1 η).im=0:=by intro η;change ((if η∈v then (1:ℂ) else 0)).im=0;split_ifs <;> simp
  have hG:∀η,(G.1 η).im=0:=by intro η;change ((if η∈s then (1:ℂ) else 0)).im=0;split_ifs <;> simp
  have H:=asepFiniteRangeKernelReflectedRealPairIntegral D hD hSym ρ hρ hρ1 p hp hpos t ht F G hF hG
  have hf:∀ z:ActualPalmConfig×ActualPalmConfig,(F.1 z.1).re*(G.1 z.2).re=(v×ˢs).indicator (fun _=>1:ActualPalmConfig×ActualPalmConfig→ℝ) z:=by
    intro z
    change (if z.1∈v then (1:ℂ) else 0).re*(if z.2∈s then (1:ℂ) else 0).re=_
    by_cases h₁:z.1∈v <;> by_cases h₂:z.2∈s <;> simp [h₁,h₂,Set.indicator]
  have hg:∀ z:ActualPalmConfig×ActualPalmConfig,(G.1 z.1).re*(F.1 z.2).re=(s×ˢv).indicator (fun _=>1:ActualPalmConfig×ActualPalmConfig→ℝ) z:=by
    intro z
    change (if z.1∈s then (1:ℂ) else 0).re*(if z.2∈v then (1:ℂ) else 0).re=_
    by_cases h₁:z.1∈s <;> by_cases h₂:z.2∈v <;> simp [h₁,h₂,Set.indicator]
  simp_rw [hf,hg] at H
  change (∫z:ActualPalmConfig×ActualPalmConfig,(v×ˢs).indicator (1:ActualPalmConfig×ActualPalmConfig→ℝ) z ∂μ.compProd K)= (∫z:ActualPalmConfig×ActualPalmConfig,(s×ˢv).indicator (1:ActualPalmConfig×ActualPalmConfig→ℝ) z ∂μ.compProd R) at H
  rw [integral_indicator_one ((actualPalmCylinderSetMeasurable hv).prod (actualPalmCylinderSetMeasurable hs)),
    integral_indicator_one ((actualPalmCylinderSetMeasurable hs).prod (actualPalmCylinderSetMeasurable hv)),measureReal_def,measureReal_def] at H
  exact (ENNReal.toReal_eq_toReal_iff _ _).mp H |>.resolve_right (by simp [measure_ne_top])

#print axioms asepFiniteRangeKernelReflectedPairLaw
end
end ASEPTwoPin
