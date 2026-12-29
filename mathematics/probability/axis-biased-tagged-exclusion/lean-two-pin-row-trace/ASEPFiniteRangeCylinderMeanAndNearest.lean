import ASEPFiniteRangeActualCylinderPhysical
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeDirectionUnitZero (ρ:ℝ) (z:Site):
    asepFiniteRangeDirectionGenerator ρ ∅ z actualPalmUnitCoeff=0:=by
  have hunit(e:Site≃Site):actualCloudPermutation e actualPalmUnitCoeff=actualPalmUnitCoeff:=by
    funext B;unfold actualCloudPermutation actualPalmUnitCoeff;simp
  funext B
  unfold asepFiniteRangeDirectionGenerator asepFiniteRangeTagMark actualCylinderPermutationDifference
  have h1(x:Site):actualPalmBulkSiteOperator ρ z x actualPalmUnitCoeff B=0:=by
    unfold actualPalmBulkSiteOperator
    split_ifs
    · rfl
    · unfold actualBulkDirectedMarkOperator
      rw [hunit]
      simp [actualBulkDirectedRateBlock,actualOccupiedBlock,actualVacancyBlock,actualPinCreation,pinSlice]
  simp [h1,hunit,actualVacancyBlock,actualPinCreation,pinSlice]

theorem asepFiniteRangeReflectedUnitZero (ρ:ℝ) (S:Finset Site) (p:Site→ℝ):
    asepFiniteRangeCylinderReflectedGenerator ρ S p ∅ actualPalmUnitCoeff=0:=by
  funext B
  unfold asepFiniteRangeCylinderReflectedGenerator
  simp [asepFiniteRangeDirectionUnitZero]

theorem asepFiniteRangeGeneratorEmptyZero (ρ:ℝ) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    asepFiniteRangeCylinderGenerator ρ S p V g ∅=0:=by
  have h:=asepFiniteRangeCylinderGeneratorAdjoint ρ S hS p ∅ V actualPalmUnitCoeff g actualPalmUnitCoeffSupport hG
  rw [asepFiniteRangeReflectedUnitZero] at h
  unfold actualCylinderCoefficientInner at h
  rw [tsum_eq_single ∅] at h
  · simpa [actualPalmUnitCoeff] using h
  · intro B hB;simp [actualPalmUnitCoeff,hB]

theorem asepFiniteRangeDirectionInjective:Function.Injective asepFiniteRangeDirection:=by
  intro i j h;fin_cases i <;> fin_cases j <;> simp [asepFiniteRangeDirection,actualNearestTagKind,actualPalmDirection] at h ⊢

theorem asepFiniteRangeDirectionNearestExact (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (i:Fin 4):
    asepFiniteRangeDirectionGenerator ρ V (asepFiniteRangeDirection i) g=actualPalmDirectionGenerator ρ V (actualNearestTagKind i) g:=by
  funext B
  unfold asepFiniteRangeDirectionGenerator actualPalmDirectionGenerator
  rw [asepFiniteRangeTagNearestExact]
  rfl

theorem asepFiniteRangeGeneratorNearestExact (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    asepFiniteRangeCylinderGenerator ρ asepFiniteRangeUnitSupport p V g=
      actualPalmCylinderGenerator ρ (fun i=>p (asepFiniteRangeDirection i)) V g:=by
  funext B
  unfold asepFiniteRangeCylinderGenerator asepFiniteRangeUnitSupport actualPalmCylinderGenerator
  rw [Finset.sum_image (fun a _ b _ h=>asepFiniteRangeDirectionInjective h)]
  apply Finset.sum_congr rfl
  intro i _
  rw [asepFiniteRangeDirectionNearestExact]

#print axioms asepFiniteRangeDirectionUnitZero
#print axioms asepFiniteRangeReflectedUnitZero
#print axioms asepFiniteRangeGeneratorEmptyZero
#print axioms asepFiniteRangeDirectionInjective
#print axioms asepFiniteRangeDirectionNearestExact
#print axioms asepFiniteRangeGeneratorNearestExact
end
end ASEPTwoPin
