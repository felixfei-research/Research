import ASEPFiniteRangePhysicalGlobalLaw
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
def asepFiniteRangePhysicalInfiniteLaw (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(r:ℝ):ProbabilityMeasure ASEPJ1InfiniteCadlagPath:=
  letI:IsProbabilityMeasure (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  ⟨Measure.map (asepFiniteRangePhysicalInfinitePath D ρ p r) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
   Measure.isProbabilityMeasure_map (asepFiniteRangePhysicalInfinitePathMeasurable D ρ p r).aemeasurable⟩
def asepBrownianInfiniteCadlagLaw (A B C:ℝ):ProbabilityMeasure ASEPJ1InfiniteCadlagPath:=
  ⟨Measure.map asepBrownianInfinitePath (asepBrownianVectorBorelLaw A B C),Measure.isProbabilityMeasure_map asepBrownianInfinitePathMeasurable.aemeasurable⟩
theorem asepFiniteRangePhysicalInfiniteWeakFromGlobal (D:Finset Site)(ρ:ℝ)(hρ:0<ρ)(hρ1:ρ<1)(p:Site→ℝ)(hp:∀i,0≤p i)(A B C:ℝ)
    (H:Tendsto (asepFiniteRangePhysicalGlobalFamilyLaw D ρ hρ hρ1 p hp) atTop (𝓝 (asepBrownianGlobalFamilyLaw A B C))):
    Tendsto (asepFiniteRangePhysicalInfiniteLaw D ρ hρ hρ1 p hp) atTop (𝓝 (asepBrownianInfiniteCadlagLaw A B C)):=by
  apply asepGenericProbabilityWeakFromBL atTop
  intro f L hL M hM hf
  let s:Set ASEPJ1HorizonFamily:={x|asepJ1ConsistentHorizon x}
  have hs:s.Nonempty:=⟨asepBrownianGlobalFamily 0,asepBrownianGlobalFamilyConsistent 0⟩
  obtain ⟨g,hg,hgB,hgf⟩:=asepGenericBoundedLipschitzSubtypeExtension s hs f L hL M hM hf
  let G:BoundedContinuousFunction ASEPJ1HorizonFamily ℝ:=
    ⟨⟨g,hg.continuous⟩,⟨2*M,fun x y=>by rw [Real.dist_eq];exact (abs_sub _ _).trans (by linarith [hgB x,hgB y])⟩⟩
  have h:=(ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp H) G
  have hI(r:ℝ):
    (∫x,f x ∂(asepFiniteRangePhysicalInfiniteLaw D ρ hρ hρ1 p hp r:Measure ASEPJ1InfiniteCadlagPath))=
      ∫x,G x ∂(asepFiniteRangePhysicalGlobalFamilyLaw D ρ hρ hρ1 p hp r:Measure ASEPJ1HorizonFamily):=by
    have h1:(∫x,f x ∂(asepFiniteRangePhysicalInfiniteLaw D ρ hρ hρ1 p hp r:Measure ASEPJ1InfiniteCadlagPath))=
      ∫z,f (asepFiniteRangePhysicalInfinitePath D ρ p r z) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp:=
        integral_map (asepFiniteRangePhysicalInfinitePathMeasurable D ρ p r).aemeasurable hL.continuous.measurable.aestronglyMeasurable
    have h2:(∫x,G x ∂(asepFiniteRangePhysicalGlobalFamilyLaw D ρ hρ hρ1 p hp r:Measure ASEPJ1HorizonFamily))=
      ∫z,G (asepFiniteRangePhysicalGlobalFamily D ρ p r z) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp:=
        integral_map (asepFiniteRangePhysicalGlobalFamilyMeasurable D ρ p r).aemeasurable G.continuous.measurable.aestronglyMeasurable
    rw [h1,h2]
    exact integral_congr_ae (Eventually.of_forall fun z=>(hgf (asepFiniteRangePhysicalInfinitePath D ρ p r z)).symm)
  have hI':(∫x,f x ∂(asepBrownianInfiniteCadlagLaw A B C:Measure ASEPJ1InfiniteCadlagPath))=
      ∫x,G x ∂(asepBrownianGlobalFamilyLaw A B C:Measure ASEPJ1HorizonFamily):=by
    have h1:(∫x,f x ∂(asepBrownianInfiniteCadlagLaw A B C:Measure ASEPJ1InfiniteCadlagPath))=
      ∫z,f (asepBrownianInfinitePath z) ∂asepBrownianVectorBorelLaw A B C:=
        integral_map asepBrownianInfinitePathMeasurable.aemeasurable hL.continuous.measurable.aestronglyMeasurable
    have h2:(∫x,G x ∂(asepBrownianGlobalFamilyLaw A B C:Measure ASEPJ1HorizonFamily))=
      ∫z,G (asepBrownianGlobalFamily z) ∂asepBrownianVectorBorelLaw A B C:=
        integral_map asepBrownianGlobalFamilyMeasurable.aemeasurable G.continuous.measurable.aestronglyMeasurable
    rw [h1,h2]
    exact integral_congr_ae (Eventually.of_forall fun z=>(hgf (asepBrownianInfinitePath z)).symm)
  simp_rw [hI,hI']
  exact h
theorem asepFiniteRangePhysicalPaperInfiniteFCLT (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}∪{z:Site|-z∈S∧0<p (-z)})=⊤):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg
    let X:=asepFiniteRangeMarkedAxisDisplacement D
    ∃A B C:ℝ,
      0<A∧0<C∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*ProbabilityTheory.covariance (X 0 T) (X 0 T) μ) atTop (𝓝 (A^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*ProbabilityTheory.covariance (X 1 T) (X 1 T) μ) atTop (𝓝 (B^2+C^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*ProbabilityTheory.covariance (X 0 T) (X 1 T) μ) atTop (𝓝 (A*B)))∧
      Tendsto (fun T:NNReal=>asepFiniteRangePhysicalInfiniteLaw D ρ hρ hρ1 q.rate q.nonneg (Real.sqrt (T:ℝ))) atTop
        (𝓝 (asepBrownianInfiniteCadlagLaw A B C)):=by
  intro D q μ X
  have hg:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤:=by
    rw [←asepPositiveSupportSymmetrizedClosure]
    exact hgen
  obtain ⟨u,v,A,B,C,hA,hC,hGram,hCov,H⟩:=asepFiniteRangeGeneratingSupportUnconditionalPhysicalAllHorizonFCLTCovariance ρ hρ hρ1 S hS p hp hpos hv hg
  let U:=asepFiniteRangeRawTagArrowField ρ D q.rate 0+u
  let Z:=asepFiniteRangeRawTagArrowField ρ D q.rate 1+v
  have h1:A^2=‖U‖^2:=by simpa [U] using hGram 1 0
  have h2:B^2+C^2=‖Z‖^2:=by simpa [Z] using hGram 0 1
  have h3:A*B=(inner ℂ U Z).re:=by
    have h:(A+B)^2+C^2=‖U+Z‖^2:=by simpa [U,Z] using hGram 1 1
    rw [norm_add_sq (𝕜:=ℂ)] at h
    change (A+B)^2+C^2=‖U‖^2+2*(inner ℂ U Z).re+‖Z‖^2 at h
    linarith [h1,h2]
  refine ⟨A,B,C,hA,hC,?_,?_⟩
  · rw [h1,h2,h3]
    unfold X μ
    simp_rw [asepFiniteRangeMarkedRawDisplacementCovariance D (asepFiniteRangeCarrierNonzero S hS) ρ hρ hρ1 q.rate q.nonneg]
    simpa [pow_two] using hCov
  · have hglob:=asepFiniteRangePhysicalGlobalWeakFromHorizon D ρ hρ hρ1 q.rate q.nonneg A B C (by
      intro N
      rw [asepBrownianInfiniteHorizonLawEquality,←asepBrownianHorizonCadlagLawScaling]
      exact H _ (asepJ1IntegerHorizonPos N))
    exact (asepFiniteRangePhysicalInfiniteWeakFromGlobal D ρ hρ hρ1 q.rate q.nonneg A B C hglob).comp asepBrownianDiffusiveSqrtAtTop
#print axioms asepFiniteRangePhysicalInfiniteWeakFromGlobal
#print axioms asepFiniteRangePhysicalPaperInfiniteFCLT
end
end ASEPTwoPin
