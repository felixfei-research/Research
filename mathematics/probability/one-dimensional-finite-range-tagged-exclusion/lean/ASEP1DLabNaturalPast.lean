import ASEP1DParticleLabWeightedDynkinFubini
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
abbrev LabTrajectory:=NNReal→ℤ→Bool
def labPastRestrict (s:NNReal) (a:LabTrajectory):{r:NNReal//r≤s}→ℤ→Bool:=fun r=>a r.1
def labPast (s:NNReal):MeasurableSpace LabTrajectory:=MeasurableSpace.comap (labPastRestrict s) inferInstance
theorem labPast_le (s:NNReal):labPast s≤(inferInstance:MeasurableSpace LabTrajectory):=by
  unfold labPast
  apply Measurable.comap_le
  exact measurable_pi_lambda _ (fun r:{r:NNReal//r≤s}=>measurable_pi_apply r.1)
theorem labPast_eval (s t:NNReal) (ht:t≤s):@Measurable _ _ (labPast s) _ (fun a:LabTrajectory=>a t):=by
  letI:MeasurableSpace LabTrajectory:=labPast s
  have h:Measurable (labPastRestrict s):=Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨t,ht⟩:{r:NNReal//r≤s})).comp h
theorem labTrajectory_past (S:Finset ℤ) (s:NNReal):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) (labPast s) (labTrajectory S):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s
  apply Measurable.of_comap_le
  unfold labPast
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply measurable_pi_lambda
  intro r
  exact (actualLabOccupation_adapted S r.1).mono (asepFiniteRangeMarkedNaturalPastMono _ r.2) le_rfl
theorem holeLabTrajectory_past (S:Finset ℤ) (s:NNReal):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) (labPast s) (holeLabTrajectory S):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s
  apply Measurable.of_comap_le
  unfold labPast
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply measurable_pi_lambda
  intro r
  exact labComplement_measurable.comp ((actualLabOccupation_adapted S r.1).mono (asepFiniteRangeMarkedNaturalPastMono _ r.2) le_rfl)
#print axioms labPast_le
#print axioms labPast_eval
#print axioms labTrajectory_past
#print axioms holeLabTrajectory_past
end
end ASEP1D
