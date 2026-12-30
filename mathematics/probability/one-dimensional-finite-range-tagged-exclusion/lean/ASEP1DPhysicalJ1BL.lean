import ASEP1DPhysicalAxisGaussianData
import ASEPFiniteRangeGeneratingSupportPhysicalJ1BL
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
open ASEPTwoPin
namespace ASEP1D
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem actualPhysicalJ1BL (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hRange:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    let D:=embeddedSupport S
    let q:=embeddedRate p
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q
    ∃c:ℝ,(1-ρ)*|meanJump S p|≤c∧0<c∧
      (∀s t:NNReal,Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,F 0 (T*s) ω*F 0 (T*t) ω∂μ)) atTop (𝓝 (((min s t:NNReal):ℝ)*c)))∧
      (∀g:ASEPJ1Path→ℝ,∀L:NNReal,LipschitzWith L g→∀M:ℝ,0≤M→(∀x,|g x|≤M)→
        Tendsto (fun r:ℝ=>∫z,g z ∂(asepFiniteRangePhysicalJ1Law D ρ hρ hρ1 q (embeddedRate_nonneg p hp) r : Measure ASEPJ1Path)) atTop
          (𝓝 (∫x,g x ∂(asepBrownianJ1Law (Real.sqrt c) 0 0:Measure ASEPJ1Path)))):=by
  intro D q μ F
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨c,hc1,hc,hF,h0,hCov,hWeak⟩:=actualPhysicalAxisGaussianData ρ hρ hρ1 S p hp hS hsym L hRange hZ hpos hgen hm
  have hT:∀k,asepAllHorizonGridTight μ (F k):=embeddedCenteredAxis_gridTight ρ hρ hρ1 S p hp hS hsym L hRange hZ hpos hgen hm
  have H:=asepGenericPhysicalUniformFunctionalLimit μ F h0 (fun k t=>(hF k t).aestronglyMeasurable.aemeasurable) hT (Real.sqrt c) 0 0 hWeak
  refine ⟨c,hc1,hc,hCov,?_⟩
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
  have hm(r:ℝ):AEStronglyMeasurable (fun z=>G (asepPhysicalScaledPath (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q) r z)) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q (embeddedRate_nonneg p hp)):=
    (Complex.continuous_ofReal.measurable.comp (hL.continuous.measurable.comp (asepFiniteRangePhysicalJ1PathMeasurable D ρ q r))).aestronglyMeasurable
  have h:=H G L hGL M hM hB hm
  have hI(r:ℝ):(∫z,g z ∂(asepFiniteRangePhysicalJ1Law D ρ hρ hρ1 q (embeddedRate_nonneg p hp) r:Measure ASEPJ1Path))=
    ∫z,g (asepFiniteRangePhysicalJ1Path D ρ q r z) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q (embeddedRate_nonneg p hp):=
      integral_map (asepFiniteRangePhysicalJ1PathMeasurable D ρ q r).aemeasurable hL.continuous.measurable.aestronglyMeasurable
  have hI':(∫x,g x ∂(asepBrownianJ1Law (Real.sqrt c) 0 0:Measure ASEPJ1Path))=
    ∫x,g (asepJ1ContinuousPath x) ∂asepBrownianVectorBorelLaw (Real.sqrt c) 0 0:=
      integral_map asepJ1ContinuousPathLipschitz.continuous.measurable.aemeasurable hL.continuous.measurable.aestronglyMeasurable
  change Tendsto (fun r:ℝ=>∫z,(g (asepFiniteRangePhysicalJ1Path D ρ q r z):ℂ) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q (embeddedRate_nonneg p hp)) atTop
    (𝓝 (∫x,(g (asepJ1ContinuousPath x):ℂ) ∂asepBrownianVectorBorelLaw (Real.sqrt c) 0 0)) at h
  simp_rw [integral_complex_ofReal,←hI,←hI'] at h
  have h':=Complex.continuous_re.continuousAt.tendsto.comp h
  simpa using h'
#print axioms actualPhysicalJ1BL
end
end ASEP1D
