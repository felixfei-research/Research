import ASEPFiniteRangeGeneratorMatrixBounds
import ASEPActualPalmGeneratorMatrixRepresentation
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeGeneratorMatrixRepresentation (ρ:ℝ) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (B:Finset Site):
    asepFiniteRangeCylinderGenerator ρ S p V g B=∑C∈V.powerset,asepFiniteRangeGeneratorMatrix ρ S p B C*g C:=by
  have h:=asepFiniteRangeCylinderGeneratorAdjoint ρ S hS p B V (actualCloudDelta B) g (actualCloudDeltaSupport B) hG
  rw [actualCylinderCoefficientInnerDeltaLeft,actualCylinderCoefficientInnerFiniteRight V _ g hG] at h
  rw [h]
  apply Finset.sum_congr rfl;intro C _
  rw [asepFiniteRangeGeneratorMatrixAdjoint ρ S hS p]
  rfl

theorem asepFiniteRangeGeneratorMatrixRepresentationDegree (ρ:ℝ) (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (m:ℕ) (hm:actualDegreeAtMost m g) (B:Finset Site):
    asepFiniteRangeCylinderGenerator ρ S p V g B=∑C∈V.powerset.filter (fun C=>C.card≤m),asepFiniteRangeGeneratorMatrix ρ S p B C*g C:=by
  rw [asepFiniteRangeGeneratorMatrixRepresentation ρ S hS p V g hG]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro C hC hC'
  have hh:¬C.card≤m:=fun h=>hC' (Finset.mem_filter.mpr ⟨hC,h⟩)
  rw [hm C (by omega),mul_zero]

#print axioms asepFiniteRangeGeneratorMatrixRepresentation
#print axioms asepFiniteRangeGeneratorMatrixRepresentationDegree
end
end ASEPTwoPin
