import ASEPActualPalmCommonCoreAndAdjoint
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

abbrev ActualPalmArrowMark:=Fin 4×Option Site
def actualPalmArrowUpdate (a:ActualPalmArrowMark) (η:Site→Bool):Site→Bool:=
  let j:=actualNearestTagKind a.1
  let z:=actualPalmDirection j
  match a.2 with
  | none=>if η (squeezeSite z) then η else η∘actualPalmSiteEquiv j
  | some x=>if x=0∨x= -z then η else
    if η (squeezeSite x) && !(η (squeezeSite (x+z))) then η∘Equiv.swap (squeezeSite x) (squeezeSite (x+z)) else η

def actualPalmArrowCylinderSet (V:Finset Site):Finset ActualPalmArrowMark:=
  Finset.univ.biUnion fun i:Fin 4=>
    insert (i,none) ((actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))).image fun x=>(i,some x))

theorem actualPalmArrowBulkUpdateIncrement (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (η:Site→Bool) (i:Fin 4) (x:Site):
    actualCylinderEval ρ s V g (actualPalmArrowUpdate (i,some x) η)-actualCylinderEval ρ s V g η=
      actualPalmBulkPhysicalSiteIncrement ρ s V (actualPalmDirection (actualNearestTagKind i)) x g η:=by
  unfold actualPalmArrowUpdate actualPalmBulkPhysicalSiteIncrement
  dsimp only
  by_cases hx:x=0∨x= -actualPalmDirection (actualNearestTagKind i)
  · simp [hx]
  · simp only [if_neg hx]
    cases h1:η (squeezeSite x) <;> cases h2:η (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) <;>
      simp [h1,h2,actualBulkOccupancy]

theorem actualPalmArrowTagUpdateIncrement (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (η:Site→Bool) (i:Fin 4):
    actualCylinderEval ρ s V g (actualPalmArrowUpdate (i,none) η)-actualCylinderEval ρ s V g η=
      actualPalmTaggedPhysicalIncrement ρ s V (actualNearestTagKind i) g η:=by
  unfold actualPalmArrowUpdate actualPalmTaggedPhysicalIncrement
  dsimp only
  cases h:η (squeezeSite (actualPalmDirection (actualNearestTagKind i))) <;> simp [h,actualBulkOccupancy]

#print axioms actualPalmArrowBulkUpdateIncrement
#print axioms actualPalmArrowTagUpdateIncrement
end
end ASEPTwoPin
