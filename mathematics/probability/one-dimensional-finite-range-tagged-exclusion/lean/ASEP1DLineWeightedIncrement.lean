import ASEP1DLineDynkinIncrement
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
theorem lineDynkinIncrement_weightedZero (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (s d:NNReal)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g)
    (hgI:Integrable g (pathLaw S ρ hρ hρ1 p hp)):
    ∫ω,g ω*lineDynkinIncrement m S hS p hp L hL hZ F s d ω∂pathLaw S ρ hρ hρ1 p hp=0:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let X:=lineDynkinIncrement m S hS p hp L hL hZ F s d
  have hM:=lineDynkinIncrement_measurable m S hS p hp L hL hZ F s d
  obtain ⟨C,hC⟩:=F.2.2.1
  obtain ⟨D,hD⟩:=(lineGeneratorLinear m S hS p hp L hL hZ F).2.2.1
  have hB:=lineDynkinIncrement_bound m S hS p hp L hL hZ F s d C D hC hD
  have hI:Integrable X μ:=Integrable.of_bound hM.stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall fun ω=>by rw [Real.norm_eq_abs];exact hB ω)
  have hW:=integrable_boundedRight μ g X hgI hM _ hB
  exact actualPalmIntegrablePastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE _ _) μ X hI
    (lineDynkinIncrement_setZero m S hS ρ hρ hρ1 p hp hpos L hL hZ F s d) g hg hW
theorem lineObserved_shiftedWeightedDynkin (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (s d:NNReal)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) g)
    (hgI:Integrable g (pathLaw S ρ hρ hρ1 p hp)):
    (∫ω,g ω*F.1 (lineObserved m S ω (s+d))∂pathLaw S ρ hρ hρ1 p hp)-(∫ω,g ω*F.1 (lineObserved m S ω s)∂pathLaw S ρ hρ hρ1 p hp)=
      ∫v in 0..(d:ℝ),∫ω,g ω*(lineGeneratorLinear m S hS p hp L hL hZ F).1 (lineObserved m S ω (s+v.toNNReal))∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let X:=fun ω t=>lineObserved m S ω (s+t)
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  have hX:Measurable (Function.uncurry X):=by
    have h:Measurable (fun q:PathTime S=>((q.1,s+q.2):PathTime S)):=measurable_fst.prodMk (measurable_const.add measurable_snd)
    change Measurable ((Function.uncurry (lineObserved m S)) ∘ (fun q:PathTime S=>(q.1,s+q.2)))
    exact (lineObserved_jointMeasurable m S).comp h
  obtain ⟨hF,⟨C,hC⟩,_⟩:=F.2
  obtain ⟨hG,⟨D,hD⟩,_⟩:=G.2
  have hDyn:∀B,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B→∫ω in B,(F.1 (X ω d)-F.1 (X ω 0)-∫v in 0..(d:ℝ),G.1 (X ω v.toNNReal))∂μ=0:=by
    intro B hB
    have H:=lineDynkinIncrement_setZero m S hS ρ hρ hρ1 p hp hpos L hL hZ F s d B hB
    unfold lineDynkinIncrement at H
    have e:∀ω:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S),(∫v in 0..(d:ℝ),G.1 (X ω v.toNNReal))=∫v in (s:ℝ)..((s+d:NNReal):ℝ),G.1 (lineObserved m S ω v.toNNReal):=fun ω=>shiftedTime_integral (fun t=>G.1 (lineObserved m S ω t)) s d
    simp_rw [e]
    unfold X
    simp only [add_zero]
    exact H
  have H:=weightedDynkin_integrableMultiplier μ _ (asepFiniteRangeMarkedNaturalPastLE _ _) X hX F.1 G.1 hF hG C D hC hD d hDyn g hg hgI
  simpa only [X,G,add_zero] using H
#print axioms lineDynkinIncrement_weightedZero
#print axioms lineObserved_shiftedWeightedDynkin
end
end ASEP1D
