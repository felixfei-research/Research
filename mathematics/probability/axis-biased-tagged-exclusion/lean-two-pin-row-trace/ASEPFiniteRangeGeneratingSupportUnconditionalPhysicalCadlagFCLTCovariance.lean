import ASEPFiniteRangeGeneratingSupportUnconditionalPhysicalCadlagFCLT
import ASEPFiniteRangeGeneratingSupportPhysicalJ1BLCovariance
import ASEPGenericBoundedLipschitzSubtypeExtension
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepFiniteRangeGeneratingSupportUnconditionalPhysicalCadlagFCLTCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
      Tendsto (asepFiniteRangePhysicalCadlagLaw D ρ hρ hρ1 q.rate q.nonneg) atTop (𝓝 (asepBrownianCadlagLaw A B C)):=by
  intro D q μ F
  obtain ⟨u,v,A,B,C,hA,hC,hGram,hCov,H⟩:=asepFiniteRangeGeneratingSupportPhysicalJ1BLCovariance ρ hρ hρ1 S hS p hp hpos hv hgen
  refine ⟨u,v,A,B,C,hA,hC,hGram,hCov,?_⟩
  apply asepGenericProbabilityWeakFromBL atTop
  intro f L hL M hM hf
  let s:Set ASEPJ1Path:={x|asepJ1Cadlag x}
  have hs:s.Nonempty:=⟨asepJ1ContinuousPath 0,asepJ1ContinuousPathCadlag 0⟩
  obtain ⟨g,hg,hgB,hgf⟩:=asepGenericBoundedLipschitzSubtypeExtension s hs f L hL M hM hf
  have h:=H g L hg M hM hgB
  have hI(r:ℝ):
    (∫x,f x ∂(asepFiniteRangePhysicalCadlagLaw D ρ hρ hρ1 q.rate q.nonneg r:Measure ASEPJ1CadlagPath))=
      ∫x,g x ∂(asepFiniteRangePhysicalJ1Law D ρ hρ hρ1 q.rate q.nonneg r:Measure ASEPJ1Path):=by
    have h1:(∫x,f x ∂(asepFiniteRangePhysicalCadlagLaw D ρ hρ hρ1 q.rate q.nonneg r:Measure ASEPJ1CadlagPath))=
      ∫z,f (asepFiniteRangePhysicalCadlagPath D ρ q.rate r z) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg:=
        integral_map (asepFiniteRangePhysicalCadlagPathMeasurable D ρ q.rate r).aemeasurable hL.continuous.measurable.aestronglyMeasurable
    have h2:(∫x,g x ∂(asepFiniteRangePhysicalJ1Law D ρ hρ hρ1 q.rate q.nonneg r:Measure ASEPJ1Path))=
      ∫z,g (asepFiniteRangePhysicalJ1Path D ρ q.rate r z) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg:=
        integral_map (asepFiniteRangePhysicalJ1PathMeasurable D ρ q.rate r).aemeasurable hg.continuous.measurable.aestronglyMeasurable
    rw [h1,h2]
    apply integral_congr_ae;apply Eventually.of_forall;intro z
    exact (hgf (asepFiniteRangePhysicalCadlagPath D ρ q.rate r z)).symm
  have hI':(∫x,f x ∂(asepBrownianCadlagLaw A B C:Measure ASEPJ1CadlagPath))=
      ∫x,g x ∂(asepBrownianJ1Law A B C:Measure ASEPJ1Path):=by
    have h1:(∫x,f x ∂(asepBrownianCadlagLaw A B C:Measure ASEPJ1CadlagPath))=
      ∫z,f (asepBrownianCadlagPath z) ∂asepBrownianVectorBorelLaw A B C:=
        integral_map asepBrownianCadlagPathLipschitz.continuous.measurable.aemeasurable hL.continuous.measurable.aestronglyMeasurable
    have h2:(∫x,g x ∂(asepBrownianJ1Law A B C:Measure ASEPJ1Path))=
      ∫z,g (asepJ1ContinuousPath z) ∂asepBrownianVectorBorelLaw A B C:=
        integral_map asepJ1ContinuousPathLipschitz.continuous.measurable.aemeasurable hg.continuous.measurable.aestronglyMeasurable
    rw [h1,h2]
    apply integral_congr_ae;apply Eventually.of_forall;intro z
    exact (hgf (asepBrownianCadlagPath z)).symm
  simp_rw [hI,hI']
  exact h
#print axioms asepFiniteRangeGeneratingSupportUnconditionalPhysicalCadlagFCLTCovariance
end
end ASEPTwoPin
