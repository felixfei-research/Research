import ASEPFiniteRangeMarkedTimeAverageVariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeCenteredVacancyCoeff (ρ:ℝ) (p:Site→ℝ) (i:Site) (B:Finset Site):ℂ:=
  if B={squeezeSite i} then
    (-p i*Real.sqrt (ρ*(1-ρ)):ℝ) else 0

def asepFiniteRangeCenteredVacancySup (ρ:ℝ) (p:Site→ℝ) (i:Site):actualPalmCylinderSupClosure:=
  actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ)))
    {squeezeSite i} (asepFiniteRangeCenteredVacancyCoeff ρ p i)

theorem asepFiniteRangeCenteredVacancySupEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (i:Site) (η:ActualPalmConfig):
    (asepFiniteRangeCenteredVacancySup ρ p i).1 η=
      ((if asepFiniteRangeArrowGate (i,none) η=true then p i else 0)-p i*(1-ρ):ℝ):=by
  have hs:Real.sqrt (ρ*(1-ρ))≠0:=ne_of_gt (Real.sqrt_pos.2 (mul_pos hρ (sub_pos.mpr hρ1)))
  unfold asepFiniteRangeCenteredVacancySup
  rw [actualPalmSupCylinderClosedVectorEval]
  let x:=squeezeSite i
  change actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) {x} (asepFiniteRangeCenteredVacancyCoeff ρ p i) η=_
  unfold actualCylinderEval asepFiniteRangeCenteredVacancyCoeff
  change (∑ B∈({x}:Finset Site).powerset,(if B={x} then ((-p i*Real.sqrt (ρ*(1-ρ)):ℝ):ℂ) else 0)*
    (∏ y∈B,(actualBulkCentered ρ (Real.sqrt (ρ*(1-ρ))) (η y):ℂ)))=_
  rw [show ({x}:Finset Site).powerset={∅,{x}} by ext B; simp [Finset.subset_singleton_iff]]
  simp [asepFiniteRangeArrowGate,←show x=squeezeSite i by rfl,
    actualBulkCentered,actualBulkOccupancy]
  cases h:η x <;> simp [h] <;> push_cast <;> have hsC : ((Real.sqrt (ρ*(1-ρ)):ℝ):ℂ) ≠ 0 := by exact_mod_cast hs
  all_goals field_simp [hsC] <;> ring

theorem asepFiniteRangeCenteredVacancyCoeffZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (i:Site):
    actualPalmSupClosureL2Map ρ hρ hρ1 (asepFiniteRangeCenteredVacancySup ρ p i) ∅=0:=by
  unfold asepFiniteRangeCenteredVacancySup
  rw [actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (by
    intro B hB
    unfold asepFiniteRangeCenteredVacancyCoeff
    split
    · rename_i h;exfalso;exact hB (h ▸ Finset.Subset.rfl)
    · rfl)]
  change asepFiniteRangeCenteredVacancyCoeff ρ p i ∅=0
  rw [asepFiniteRangeCenteredVacancyCoeff,if_neg (Ne.symm (Finset.singleton_ne_empty _))]

#print axioms asepFiniteRangeCenteredVacancySupEval
#print axioms asepFiniteRangeCenteredVacancyCoeffZero
end
end ASEPTwoPin
