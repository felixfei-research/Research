import ASEPFiniteRangeGeneratingSupportUnconditionalPhysicalUniformFunctional
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
local instance : MeasurableSpace ASEPBrownianInterval := borel _
set_option maxHeartbeats 10000000
theorem asepFiniteRangeMarkedCenteredDisplacementMeasurable (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(k:Fin 2)(T:NNReal):
    Measurable (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k T):=by
  unfold asepFiniteRangeMarkedCenteredAxisDisplacement asepFiniteRangeMarkedAxisDisplacement
  exact (Finset.measurable_sum _ (fun i _=>measurable_const.mul ((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp ((measurable_pi_apply i).comp (asepFiniteRangeMarkedCountRegularizationMeasurable D T))))).sub_const _
theorem asepFiniteRangePhysicalScaledPathMeasurable (D:Finset Site)(ρ:ℝ)(p:Site→ℝ)(r:ℝ):
    Measurable (asepPhysicalScaledPath (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p) r):=by
  apply measurable_pi_lambda
  intro k
  apply measurable_pi_lambda
  intro t
  unfold asepPhysicalScaledPath
  exact measurable_const.mul (asepFiniteRangeMarkedCenteredDisplacementMeasurable D ρ p k _)
theorem asepFiniteRangeGeneratingSupportPhysicalCoordinateFunctional (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg
    let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate
    ∃u v:ASEPFiniteRangeArrowL2 D,∃A B C:ℝ,
      let U:=asepFiniteRangeRawTagArrowField ρ D q.rate 0+u
      let Z:=asepFiniteRangeRawTagArrowField ρ D q.rate 1+v
      0<A∧0<C∧(∀a b:ℝ,(A*a+B*b)^2+(C*b)^2=‖(a:ℂ)•U+(b:ℂ)•Z‖^2)∧
      (∀g:ASEPVectorPathFunction→ℂ,Measurable g→∀L:NNReal,asepUniformLipschitzPathTest g L→∀M:ℝ,0≤M→(∀x,‖g x‖≤M)→
        Tendsto (fun r:ℝ=>∫z,g (asepPhysicalScaledPath F r z) ∂μ) atTop
          (𝓝 (∫x,g (asepContinuousVectorEval x) ∂asepBrownianVectorBorelLaw A B C))) :=by
  intro D q μ F
  obtain ⟨u,v,A,B,C,hA,hC,hGram,H⟩:=asepFiniteRangeGeneratingSupportUnconditionalPhysicalUniformFunctional ρ hρ hρ1 S hS p hp hpos hv hgen
  refine ⟨u,v,A,B,C,hA,hC,hGram,?_⟩
  intro g hg L hL M hM hB
  exact H g L hL M hM hB (fun r=>(hg.comp (asepFiniteRangePhysicalScaledPathMeasurable D ρ q.rate r)).aestronglyMeasurable)
#print axioms asepFiniteRangeMarkedCenteredDisplacementMeasurable
#print axioms asepFiniteRangePhysicalScaledPathMeasurable
#print axioms asepFiniteRangeGeneratingSupportPhysicalCoordinateFunctional
end
end ASEPTwoPin
