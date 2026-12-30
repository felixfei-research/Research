import ASEPGenericPhysicalUniformFunctionalLimit
import ASEPFiniteRangeGeneratingSupportUnconditionalPhysicalJointWeakCovariance
import ASEPFiniteRangeGeneratingSupportUnconditionalPhysicalGridTight
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepFiniteRangeGeneratingSupportUnconditionalPhysicalUniformFunctionalCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(F 0 T a)^2 ∂μ)) atTop (𝓝 (‖U‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(F 1 T a)^2 ∂μ)) atTop (𝓝 (‖Z‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,F 0 T a*F 1 T a ∂μ)) atTop (𝓝 (inner ℂ U Z).re))∧
      (∀g:ASEPVectorPathFunction→ℂ,∀L:NNReal,asepUniformLipschitzPathTest g L→∀M:ℝ,0≤M→(∀x,‖g x‖≤M)→
        (∀r:ℝ,AEStronglyMeasurable (fun z=>g (asepPhysicalScaledPath F r z)) μ)→
        Tendsto (fun r:ℝ=>∫z,g (asepPhysicalScaledPath F r z) ∂μ) atTop
          (𝓝 (∫x,g (asepContinuousVectorEval x) ∂asepBrownianVectorBorelLaw A B C))) :=by
  intro D q μ F
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 q.rate q.nonneg
  obtain ⟨u,v,A,B,C,hA,hC,hGram,hCov,hWeak⟩:=asepFiniteRangeGeneratingSupportUnconditionalPhysicalJointWeakCovariance ρ hρ hρ1 S hS p hp hpos hv hgen
  have hT:∀k:Fin 2,asepAllHorizonGridTight μ (F k):=asepFiniteRangeGeneratingSupportUnconditionalPhysicalGridTight ρ hρ hρ1 S hS p hp hpos hv hgen
  have hF(k:Fin 2)(t:NNReal):AEMeasurable (F k t) μ:=(asepFiniteRangeMarkedCenteredDisplacementL2 D (asepFiniteRangeCarrierNonzero S hS) ρ hρ hρ1 q.rate q.nonneg k t).aestronglyMeasurable.aemeasurable
  have h0(k:Fin 2):∀ᵐz∂μ,F k 0 z=0:=by
    filter_upwards [asepFiniteRangeMarkedCountInitialZeroAE D ρ hρ hρ1 q.rate q.nonneg] with z hz
    unfold F asepFiniteRangeMarkedCenteredAxisDisplacement asepFiniteRangeMarkedAxisDisplacement
    simp [hz]
  exact ⟨u,v,A,B,C,hA,hC,hGram,hCov,asepGenericPhysicalUniformFunctionalLimit μ F h0 hF hT A B C hWeak⟩
#print axioms asepFiniteRangeGeneratingSupportUnconditionalPhysicalUniformFunctionalCovariance
end
end ASEPTwoPin
