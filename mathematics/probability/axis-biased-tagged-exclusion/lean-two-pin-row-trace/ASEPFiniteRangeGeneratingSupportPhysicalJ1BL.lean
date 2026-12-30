import ASEPFiniteRangeMarkedPhysicalJ1Measurable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
def asepBrownianJ1Law (A B C:ℝ):ProbabilityMeasure ASEPJ1Path:=
  ⟨Measure.map asepJ1ContinuousPath (asepBrownianVectorBorelLaw A B C),Measure.isProbabilityMeasure_map asepJ1ContinuousPathLipschitz.continuous.measurable.aemeasurable⟩
def asepFiniteRangePhysicalJ1Law (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(r:ℝ):ProbabilityMeasure ASEPJ1Path:=
  letI:IsProbabilityMeasure (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  ⟨Measure.map (asepFiniteRangePhysicalJ1Path D ρ p r) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
    Measure.isProbabilityMeasure_map (asepFiniteRangePhysicalJ1PathMeasurable D ρ p r).aemeasurable⟩
theorem asepFiniteRangeGeneratingSupportPhysicalJ1BL (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    ∃u v:ASEPFiniteRangeArrowL2 D,∃A B C:ℝ,
      let U:=asepFiniteRangeRawTagArrowField ρ D q.rate 0+u
      let Z:=asepFiniteRangeRawTagArrowField ρ D q.rate 1+v
      0<A∧0<C∧(∀a b:ℝ,(A*a+B*b)^2+(C*b)^2=‖(a:ℂ)•U+(b:ℂ)•Z‖^2)∧
      (∀g:ASEPJ1Path→ℝ,∀L:NNReal,LipschitzWith L g→∀M:ℝ,0≤M→(∀x,|g x|≤M)→
        Tendsto (fun r:ℝ=>∫z,g z ∂(asepFiniteRangePhysicalJ1Law D ρ hρ hρ1 q.rate q.nonneg r : Measure ASEPJ1Path)) atTop
          (𝓝 (∫x,g x ∂(asepBrownianJ1Law A B C:Measure ASEPJ1Path)))):=by
  intro D q
  obtain ⟨u,v,A,B,C,hA,hC,hGram,H⟩:=asepFiniteRangeGeneratingSupportUnconditionalPhysicalUniformFunctional ρ hρ hρ1 S hS p hp hpos hv hgen
  refine ⟨u,v,A,B,C,hA,hC,hGram,?_⟩
  intro g L hL M hM hg
  let G:ASEPVectorPathFunction→ℂ:=fun x=>(g ⟨x⟩:ℂ)
  have hGL:asepUniformLipschitzPathTest G L:=by
    intro x y d hd hxy
    have H:=hL.dist_le_mul ⟨x⟩ ⟨y⟩
    rw [Real.dist_eq] at H
    change ‖(g ⟨x⟩:ℂ)-(g ⟨y⟩:ℂ)‖≤_
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact H.trans (mul_le_mul_of_nonneg_left (asepJ1DistUniformControl ⟨x⟩ ⟨y⟩ d hd hxy) L.coe_nonneg)
  have hB(x:ASEPVectorPathFunction):‖G x‖≤M:=by simpa [G] using hg ⟨x⟩
  have hm(r:ℝ):AEStronglyMeasurable (fun z=>G (asepPhysicalScaledPath (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate) r z)) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg):=
    (Complex.continuous_ofReal.measurable.comp (hL.continuous.measurable.comp (asepFiniteRangePhysicalJ1PathMeasurable D ρ q.rate r))).aestronglyMeasurable
  have h:=H G L hGL M hM hB hm
  have hI(r:ℝ):(∫z,g z ∂(asepFiniteRangePhysicalJ1Law D ρ hρ hρ1 q.rate q.nonneg r:Measure ASEPJ1Path))=
    ∫z,g (asepFiniteRangePhysicalJ1Path D ρ q.rate r z) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg:=
      integral_map (asepFiniteRangePhysicalJ1PathMeasurable D ρ q.rate r).aemeasurable hL.continuous.measurable.aestronglyMeasurable
  have hI':(∫x,g x ∂(asepBrownianJ1Law A B C:Measure ASEPJ1Path))=
    ∫x,g (asepJ1ContinuousPath x) ∂asepBrownianVectorBorelLaw A B C:=
      integral_map asepJ1ContinuousPathLipschitz.continuous.measurable.aemeasurable hL.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun r:ℝ=>∫z,(g (asepFiniteRangePhysicalJ1Path D ρ q.rate r z):ℂ) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg) atTop
    (𝓝 (∫x,(g (asepJ1ContinuousPath x):ℂ) ∂asepBrownianVectorBorelLaw A B C)) at h
  simp_rw [integral_complex_ofReal,←hI,←hI'] at h
  have h':=Complex.continuous_re.continuousAt.tendsto.comp h
  simpa using h'
#print axioms asepFiniteRangeGeneratingSupportPhysicalJ1BL
end
end ASEPTwoPin
