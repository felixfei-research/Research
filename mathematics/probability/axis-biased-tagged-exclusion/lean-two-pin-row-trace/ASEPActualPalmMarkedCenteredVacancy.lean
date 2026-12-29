import ASEPActualPalmMarkedTimeAverageVariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmCenteredVacancyCoeff (ρ:ℝ) (p:Fin 4→ℝ) (i:Fin 4) (B:Finset Site):ℂ:=
  if B={squeezeSite (actualPalmDirection (actualNearestTagKind i))} then
    (-p i*Real.sqrt (ρ*(1-ρ)):ℝ) else 0

def actualPalmCenteredVacancySup (ρ:ℝ) (p:Fin 4→ℝ) (i:Fin 4):actualPalmCylinderSupClosure:=
  actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ)))
    {squeezeSite (actualPalmDirection (actualNearestTagKind i))} (actualPalmCenteredVacancyCoeff ρ p i)

theorem actualPalmCenteredVacancySupEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (i:Fin 4) (η:ActualPalmConfig):
    (actualPalmCenteredVacancySup ρ p i).1 η=
      ((if actualPalmArrowGate (i,none) η=true then p i else 0)-p i*(1-ρ):ℝ):=by
  have hs:Real.sqrt (ρ*(1-ρ))≠0:=ne_of_gt (Real.sqrt_pos.2 (mul_pos hρ (sub_pos.mpr hρ1)))
  unfold actualPalmCenteredVacancySup
  rw [actualPalmSupCylinderClosedVectorEval]
  let x:=squeezeSite (actualPalmDirection (actualNearestTagKind i))
  change actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) {x} (actualPalmCenteredVacancyCoeff ρ p i) η=_
  unfold actualCylinderEval actualPalmCenteredVacancyCoeff
  change (∑ B∈({x}:Finset Site).powerset,(if B={x} then ((-p i*Real.sqrt (ρ*(1-ρ)):ℝ):ℂ) else 0)*
    (∏ y∈B,(actualBulkCentered ρ (Real.sqrt (ρ*(1-ρ))) (η y):ℂ)))=_
  rw [show ({x}:Finset Site).powerset={∅,{x}} by ext B; simp [Finset.subset_singleton_iff]]
  simp [actualPalmArrowGate,actualPalmTagGate,←show x=squeezeSite (actualPalmDirection (actualNearestTagKind i)) by rfl,
    actualBulkCentered,actualBulkOccupancy]
  cases h:η x <;> simp [h] <;> push_cast <;> have hsC : ((Real.sqrt (ρ*(1-ρ)):ℝ):ℂ) ≠ 0 := by exact_mod_cast hs
  all_goals field_simp [hsC] <;> ring

theorem actualPalmCenteredVacancyCoeffZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (i:Fin 4):
    actualPalmSupClosureL2Map ρ hρ hρ1 (actualPalmCenteredVacancySup ρ p i) ∅=0:=by
  unfold actualPalmCenteredVacancySup
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (by
    intro B hB
    unfold actualPalmCenteredVacancyCoeff
    split
    · rename_i h;exfalso;exact hB (h ▸ Finset.Subset.rfl)
    · rfl)]
  change actualPalmCenteredVacancyCoeff ρ p i ∅=0
  rw [actualPalmCenteredVacancyCoeff,if_neg (Ne.symm (Finset.singleton_ne_empty _))]

#print axioms actualPalmCenteredVacancySupEval
#print axioms actualPalmCenteredVacancyCoeffZero
end
end ASEPTwoPin
