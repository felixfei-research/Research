import ASEP1DPhysicalJ1BL
import ASEPFiniteRangeGeneratingSupportUnconditionalPhysicalCadlagFCLT
import ASEPFiniteRangeGeneratingSupportPhysicalJ1BLCovariance
import ASEPGenericBoundedLipschitzSubtypeExtension
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
open ASEPTwoPin
namespace ASEP1D
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem actualPhysicalCadlagFCLTCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure (labPositiveSteps S p)=⊤) (hm:(∑z∈S,p z*(z:ℝ))≠0):
    let D:=embeddedSupport S
    let q:=embeddedRate p
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let F:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q
    ∃c:ℝ,(1-ρ)*|meanJump S p|≤c∧0<c∧
      (∀s t:NNReal,Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫ω,F 0 (T*s) ω*F 0 (T*t) ω∂μ)) atTop (𝓝 (((min s t:NNReal):ℝ)*c)))∧
      Tendsto (asepFiniteRangePhysicalCadlagLaw D ρ hρ hρ1 q (embeddedRate_nonneg p hp)) atTop (𝓝 (asepBrownianCadlagLaw (Real.sqrt c) 0 0)):=by
  intro D q μ F
  obtain ⟨c,hc1,hc,hCov,H⟩:=actualPhysicalJ1BL ρ hρ hρ1 S p hp hS hsym L hL hZ hpos hgen hm
  refine ⟨c,hc1,hc,hCov,?_⟩
  apply asepGenericProbabilityWeakFromBL atTop
  intro f L hL M hM hf
  let s:Set ASEPJ1Path:={x|asepJ1Cadlag x}
  have hs:s.Nonempty:=⟨asepJ1ContinuousPath 0,asepJ1ContinuousPathCadlag 0⟩
  obtain ⟨g,hg,hgB,hgf⟩:=asepGenericBoundedLipschitzSubtypeExtension s hs f L hL M hM hf
  have h:=H g L hg M hM hgB
  have hI(r:ℝ):
    (∫x,f x ∂(asepFiniteRangePhysicalCadlagLaw D ρ hρ hρ1 q (embeddedRate_nonneg p hp) r:Measure ASEPJ1CadlagPath))=
      ∫x,g x ∂(asepFiniteRangePhysicalJ1Law D ρ hρ hρ1 q (embeddedRate_nonneg p hp) r:Measure ASEPJ1Path):=by
    have h1:(∫x,f x ∂(asepFiniteRangePhysicalCadlagLaw D ρ hρ hρ1 q (embeddedRate_nonneg p hp) r:Measure ASEPJ1CadlagPath))=
      ∫z,f (asepFiniteRangePhysicalCadlagPath D ρ q r z) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q (embeddedRate_nonneg p hp):=
        integral_map (asepFiniteRangePhysicalCadlagPathMeasurable D ρ q r).aemeasurable hL.continuous.measurable.aestronglyMeasurable
    have h2:(∫x,g x ∂(asepFiniteRangePhysicalJ1Law D ρ hρ hρ1 q (embeddedRate_nonneg p hp) r:Measure ASEPJ1Path))=
      ∫z,g (asepFiniteRangePhysicalJ1Path D ρ q r z) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q (embeddedRate_nonneg p hp):=
        integral_map (asepFiniteRangePhysicalJ1PathMeasurable D ρ q r).aemeasurable hg.continuous.measurable.aestronglyMeasurable
    rw [h1,h2]
    apply integral_congr_ae;apply Eventually.of_forall;intro z
    exact (hgf (asepFiniteRangePhysicalCadlagPath D ρ q r z)).symm
  have hI':(∫x,f x ∂(asepBrownianCadlagLaw (Real.sqrt c) 0 0:Measure ASEPJ1CadlagPath))=
      ∫x,g x ∂(asepBrownianJ1Law (Real.sqrt c) 0 0:Measure ASEPJ1Path):=by
    have h1:(∫x,f x ∂(asepBrownianCadlagLaw (Real.sqrt c) 0 0:Measure ASEPJ1CadlagPath))=
      ∫z,f (asepBrownianCadlagPath z) ∂asepBrownianVectorBorelLaw (Real.sqrt c) 0 0:=
        integral_map asepBrownianCadlagPathLipschitz.continuous.measurable.aemeasurable hL.continuous.measurable.aestronglyMeasurable
    have h2:(∫x,g x ∂(asepBrownianJ1Law (Real.sqrt c) 0 0:Measure ASEPJ1Path))=
      ∫z,g (asepJ1ContinuousPath z) ∂asepBrownianVectorBorelLaw (Real.sqrt c) 0 0:=
        integral_map asepJ1ContinuousPathLipschitz.continuous.measurable.aemeasurable hg.continuous.measurable.aestronglyMeasurable
    rw [h1,h2]
    apply integral_congr_ae;apply Eventually.of_forall;intro z
    exact (hgf (asepBrownianCadlagPath z)).symm
  simp_rw [hI,hI']
  exact h
#print axioms actualPhysicalCadlagFCLTCovariance
end
end ASEP1D
