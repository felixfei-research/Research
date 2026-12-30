import ASEP1DMarkedCylinderBulkFar
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem markedArrowUpdate_splitIncrement (η:ℤ→Bool) (u z:ℤ) (F:(ℤ→Bool)→ℝ):
    F (markedArrowUpdate u z η)-F η=(F (bulkUpdate z u η)-F η)+(if u=0 then F (tagUpdate z η)-F η else 0):=by
  by_cases h:u=0
  · subst u
    have H:bulkUpdate z 0 η=η:=by ext x;simp [bulkUpdate,bulkGate]
    rw [H]
    simp [markedArrowUpdate]
  · simp [markedArrowUpdate,h]
theorem lineCylinder_generator_eval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (hS0:0∉S)
    (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (η:Site→Bool):
    actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport (embeddedSupport S) (lineCylinderWindow R))
      (asepFiniteRangeCylinderGenerator ρ (embeddedSupport S) (embeddedRate p) (lineCylinderWindow R) (lineCylinderCoeff ρ R F)) η=
      (markedEnvGenerator S p R L F (lineConfig η):ℂ):=by
  rw [asepFiniteRangeCylinderGeneratorEval ρ hρ hρ1 _ _ _ _ (lineCylinderCoeff_support ρ R F)]
  unfold asepFiniteRangePhysicalCylinderGenerator embeddedSupport markedEnvGenerator
  rw [Finset.sum_map]
  push_cast
  apply Finset.sum_congr rfl
  intro z hz
  change (embeddedRate p (lineSite z):ℂ)*asepFiniteRangePhysicalDirectionGenerator _ _ _ (lineSite z) _ η=_
  rw [embeddedRate_line,asepFiniteRangePhysicalDirectionGenerator,
    lineCylinder_bulkGenerator_sum ρ hρ hρ1 R L hR hL F hF z (hZ z hz) η,
    lineCylinder_tagIncrement_eq ρ hρ hρ1 R F hF z (fun h=>hS0 (h ▸ hz)) η]
  congr 1
  let ξ:=lineConfig η
  let T:=Finset.Icc (-(R+L)) (R+L)
  have H:(∑u∈T,(F (bulkUpdate z u ξ)-F ξ))+(F (tagUpdate z ξ)-F ξ)=∑u∈T,(F (markedArrowUpdate u z ξ)-F ξ):=by
    simp_rw [markedArrowUpdate_splitIncrement]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
  exact_mod_cast H
#print axioms markedArrowUpdate_splitIncrement
#print axioms lineCylinder_generator_eval
end
end ASEP1D
