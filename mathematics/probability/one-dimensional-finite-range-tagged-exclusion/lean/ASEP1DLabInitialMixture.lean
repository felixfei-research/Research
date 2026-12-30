import ASEP1DLabParticleHole
import ASEP1DLabPatternCondition
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem linePatternExt (μ ν:Measure (ℤ→Bool)) [IsProbabilityMeasure μ]
    (h:∀A B:Finset ℤ,Disjoint A B→μ (patternEvent A B)=ν (patternEvent A B)):μ=ν:=by
  apply lineCylinderProbabilityExt
  intro C hC
  obtain ⟨V,hV⟩:=hC
  rw [lineCylinderSet_preimage C V hV,←Measure.map_apply (finiteRestriction_measurable V) MeasurableSet.of_discrete,
    ←Measure.map_apply (finiteRestriction_measurable V) MeasurableSet.of_discrete]
  have he:Measure.map (finiteRestriction V) μ=Measure.map (finiteRestriction V) ν:=by
    apply Measure.ext_of_singleton
    intro b
    obtain ⟨A,B,hAB,hb⟩:=finiteRestriction_pattern V b
    rw [Measure.map_apply (finiteRestriction_measurable V) (measurableSet_singleton _),
        Measure.map_apply (finiteRestriction_measurable V) (measurableSet_singleton _),hb,h A B hAB]
  rw [he]
theorem labComplement_pattern (A B:Finset ℤ):
    labComplement ⁻¹'patternEvent A B=patternEvent B A:=by
  ext η
  simp [labComplement,patternEvent, and_comm]
theorem labComplement_palmLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    Measure.map labComplement (palmMeasure (1-ρ) (by linarith) (by linarith))=palmMeasure ρ hρ hρ1:=by
  haveI:IsProbabilityMeasure (Measure.map labComplement (palmMeasure (1-ρ) (by linarith) (by linarith))):=
    Measure.isProbabilityMeasure_map labComplement_measurable.aemeasurable
  apply linePatternExt
  intro A B hAB
  rw [Measure.map_apply labComplement_measurable (patternEvent_measurable A B hAB),labComplement_pattern,
      patternMass _ _ _ _ _ hAB.symm,patternMass ρ hρ hρ1 _ _ hAB]
  congr 1
  rw [show 1-(1-ρ)=ρ by ring,mul_comm]
theorem initialLab_particleAE (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,actualLabOccupation S a 0=labFillOrigin true (envAt S a 0):=by
  filter_upwards [tagPosition_initial S ρ hρ hρ1 p hp] with a ha
  unfold actualLabOccupation labOccupation
  rw [ha]
  funext x
  simp [labFillOrigin,palmOccupation]
theorem initialLab_particleLaw (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    Measure.map (fun a=>actualLabOccupation S a 0) (pathLaw S ρ hρ hρ1 p hp)=
      Measure.map (labFillOrigin true) (palmMeasure ρ hρ hρ1):=by
  rw [Measure.map_congr (initialLab_particleAE S ρ hρ hρ1 p hp)]
  change Measure.map (labFillOrigin true∘(fun a=>envAt S a 0)) _=_
  rw [←Measure.map_map (labFillOrigin_measurable true) (envAt_measurable S 0),envAt_stationary S hS ρ hρ hρ1 p hp 0]
theorem labComplement_fillOrigin (η:ℤ→Bool):
    labComplement (labFillOrigin true η)=labFillOrigin false (labComplement η):=by
  funext x
  unfold labComplement labFillOrigin
  split_ifs <;> rfl
theorem initialLab_holeLaw (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    Measure.map (fun a=>labComplement (actualLabOccupation S a 0)) (pathLaw S (1-ρ) (by linarith) (by linarith) (reversedLineRate p) (fun z=>hp (-z)))=
      Measure.map (labFillOrigin false) (palmMeasure ρ hρ hρ1):=by
  change Measure.map (labComplement∘(fun a=>actualLabOccupation S a 0)) _=_
  rw [←Measure.map_map labComplement_measurable (labOccupation_measurable S 0),initialLab_particleLaw S hS _ _ _ _ _,
    Measure.map_map labComplement_measurable (labFillOrigin_measurable true)]
  have he:labComplement∘labFillOrigin true=labFillOrigin false∘labComplement:=funext labComplement_fillOrigin
  rw [he,←Measure.map_map (labFillOrigin_measurable false) labComplement_measurable,labComplement_palmLaw]
#print axioms linePatternExt
#print axioms labComplement_pattern
#print axioms labComplement_palmLaw
#print axioms initialLab_particleAE
#print axioms initialLab_particleLaw
#print axioms labComplement_fillOrigin
#print axioms initialLab_holeLaw
end
end ASEP1D
