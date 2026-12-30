import ASEP1DMarkedPhysicalCylinderCoeff
import ASEPFiniteRangeActualCylinderPhysical
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem finiteRangeBulkIncrement_update (ρ s:ℝ) (V:Finset Site) (z x:Site) (g:Finset Site→ℂ) (η:Site→Bool):
    actualPalmBulkPhysicalSiteIncrement ρ s V z x g η=
      actualCylinderEval ρ s V g (asepFiniteRangeArrowUpdate (z,some x) η)-actualCylinderEval ρ s V g η:=by
  unfold actualPalmBulkPhysicalSiteIncrement asepFiniteRangeArrowUpdate asepFiniteRangeArrowGate actualPalmBulkGate asepFiniteRangeArrowPermutation
  dsimp only
  by_cases H:x=0∨x= -z
  · simp [H]
  · simp only [if_neg H]
    cases ha:η (squeezeSite x)<;>cases hb:η (squeezeSite (x+z))<;>simp [ha,hb,actualBulkOccupancy]
theorem finiteRangeTagIncrement_update (ρ s:ℝ) (V:Finset Site) (z:Site) (g:Finset Site→ℂ) (η:Site→Bool):
    asepFiniteRangeTaggedPhysicalIncrement ρ s V z g η=
      actualCylinderEval ρ s V g (asepFiniteRangeArrowUpdate (z,none) η)-actualCylinderEval ρ s V g η:=by
  unfold asepFiniteRangeTaggedPhysicalIncrement asepFiniteRangeArrowUpdate asepFiniteRangeArrowGate asepFiniteRangeArrowPermutation
  dsimp only
  cases ha:η (squeezeSite z)<;>simp [ha,actualBulkOccupancy]
theorem lineCylinder_bulkIncrement_eq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F)
    (u z:ℤ) (η:Site→Bool):
    actualPalmBulkPhysicalSiteIncrement ρ (Real.sqrt (ρ*(1-ρ))) (lineCylinderWindow R) (lineSite z) (lineSite u) (lineCylinderCoeff ρ R F) η=
      ((F (bulkUpdate z u (lineConfig η))-F (lineConfig η):ℝ):ℂ):=by
  rw [finiteRangeBulkIncrement_update,lineCylinderCoeff_eval ρ hρ hρ1 R F hF,lineCylinderCoeff_eval ρ hρ hρ1 R F hF,bulk_update_line]
  push_cast
  rfl
theorem lineCylinder_bulkIncrement_offline (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F)
    (x y z:ℤ) (hy:y≠0) (η:Site→Bool):
    actualPalmBulkPhysicalSiteIncrement ρ (Real.sqrt (ρ*(1-ρ))) (lineCylinderWindow R) (lineSite z) (x,y) (lineCylinderCoeff ρ R F) η=0:=by
  rw [finiteRangeBulkIncrement_update,lineCylinderCoeff_eval ρ hρ hρ1 R F hF,lineCylinderCoeff_eval ρ hρ hρ1 R F hF,bulk_update_offline z x y hy]
  ring
theorem lineCylinder_tagIncrement_eq (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (R:ℤ) (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F)
    (z:ℤ) (hz:z≠0) (η:Site→Bool):
    asepFiniteRangeTaggedPhysicalIncrement ρ (Real.sqrt (ρ*(1-ρ))) (lineCylinderWindow R) (lineSite z) (lineCylinderCoeff ρ R F) η=
      ((F (tagUpdate z (lineConfig η))-F (lineConfig η):ℝ):ℂ):=by
  rw [finiteRangeTagIncrement_update,lineCylinderCoeff_eval ρ hρ hρ1 R F hF,lineCylinderCoeff_eval ρ hρ hρ1 R F hF,tag_update_line z hz]
  push_cast
  rfl
#print axioms finiteRangeBulkIncrement_update
#print axioms finiteRangeTagIncrement_update
#print axioms lineCylinder_bulkIncrement_eq
#print axioms lineCylinder_bulkIncrement_offline
#print axioms lineCylinder_tagIncrement_eq
end
end ASEP1D
