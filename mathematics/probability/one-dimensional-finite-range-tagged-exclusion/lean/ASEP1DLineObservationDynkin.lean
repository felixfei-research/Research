import ASEP1DGenericWeightedDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def lineObserved (m:Bool) (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ→Bool:=
  if m then envAt S a t else actualAmbientOrderEnvAdapted S t a
theorem lineObserved_jointMeasurable (m:Bool) (S:Finset ℤ):Measurable (Function.uncurry (lineObserved m S)):=by
  cases m
  · exact actualAmbientOrderEnvAdapted_jointMeasurable S
  · exact lineConfig_measurable.comp (asepFiniteRangeMarkedEnvRegularizationJointMeasurable (embeddedSupport S))
theorem lineObserved_adapted (m:Bool) (S:Finset ℤ) (t:NNReal):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) _ (fun a=>lineObserved m S a t):=by
  cases m
  · exact actualAmbientOrderEnvAdapted_measurable S t
  · letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
    exact lineConfig_measurable.comp (measurable_fst.comp (asepFiniteRangeMarkedNaturalPastEvaluation _ t t le_rfl))
theorem lineObserved_stationary (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal):
    Measure.map (fun a=>lineObserved m S a t) (pathLaw S ρ hρ hρ1 p hp)=palmMeasure ρ hρ hρ1:=by
  cases m
  · exact actualAmbientOrderEnv_stationary S hS ρ hρ hρ1 p hp hpos t
  · exact envAt_stationary S hS ρ hρ hρ1 p hp t
theorem lineObserved_Dynkin (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:LineCylinderSpace) (t:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) B):
    (∫a in B,(F.1 (lineObserved m S a t)-F.1 (lineObserved m S a 0)-
      ∫v in 0..(t:ℝ),(lineGeneratorLinear m S hS p hp L hL hZ F).1 (lineObserved m S a v.toNNReal)) ∂pathLaw S ρ hρ hρ1 p hp)=0:=by
  let R:=physicalCylinderRadius F
  have hRF:=physicalCylinderRadius_spec F
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  cases m
  · exact ambientCylinder_adapted_Dynkin S hS ρ hρ hρ1 p hp hpos R L hRF.1 hL hZ F.1 hRF.2 hM C hC 0 t (zero_le _) B hB
  · have H:=actualMarkedCylinder_Dynkin S hS ρ hρ hρ1 p hp hpos R L hRF.1 hL hZ F.1 hRF.2 0 t B hB
    simpa only [zero_add] using H
theorem lineObserved_weightedDynkin (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (t:NNReal)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→ℝ)
    (hg:@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) 0) g)
    (hgI:Integrable g (pathLaw S ρ hρ hρ1 p hp)):
    (∫a,g a*F.1 (lineObserved m S a t) ∂pathLaw S ρ hρ hρ1 p hp)-(∫a,g a*F.1 (lineObserved m S a 0) ∂pathLaw S ρ hρ hρ1 p hp)=
      ∫v in 0..(t:ℝ),∫a,g a*(lineGeneratorLinear m S hS p hp L hL hZ F).1 (lineObserved m S a v.toNNReal) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let G:=lineGeneratorLinear m S hS p hp L hL hZ F
  haveI:IsProbabilityMeasure (pathLaw S ρ hρ hρ1 p hp):=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  obtain ⟨hF,⟨C,hC⟩,_⟩:=F.2
  obtain ⟨hG,⟨D,hD⟩,_⟩:=G.2
  exact weightedDynkin_integrableMultiplier _ _ (asepFiniteRangeMarkedNaturalPastLE _ 0) _ (lineObserved_jointMeasurable m S) F.1 G.1 hF hG C D hC hD t
    (fun B hB=>lineObserved_Dynkin m S hS ρ hρ hρ1 p hp hpos L hL hZ F t B hB) g hg hgI
#print axioms lineObserved_jointMeasurable
#print axioms lineObserved_adapted
#print axioms lineObserved_stationary
#print axioms lineObserved_Dynkin
#print axioms lineObserved_weightedDynkin
end
end ASEP1D
