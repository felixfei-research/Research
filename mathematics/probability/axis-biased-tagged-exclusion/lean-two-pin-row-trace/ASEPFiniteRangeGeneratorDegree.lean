import ASEPFiniteRangeClosedGraphWeakRateIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeTagMarkDegreeBound (ρ:ℝ) (z:Site) (m:ℕ) (g:Finset Site→ℂ)
    (h:actualDegreeAtMost m g):actualDegreeAtMost (m+1) (asepFiniteRangeTagMark ρ z g):=by
  unfold asepFiniteRangeTagMark
  apply actualVacancyBlockDegreeBound ρ _ m _
  intro B hB
  unfold actualCylinderPermutationDifference
  rw [actualCloudPermutationDegreeBound m _ g h B hB,h B hB,sub_self]

theorem asepFiniteRangeDirectionGeneratorDegreeBound (ρ:ℝ) (V:Finset Site) (z:Site) (hz:z≠0) (m:ℕ)
    (g:Finset Site→ℂ) (h:actualDegreeAtMost m g):
    actualDegreeAtMost (m+1) (asepFiniteRangeDirectionGenerator ρ V z g):=by
  intro B hB
  unfold asepFiniteRangeDirectionGenerator
  simp_rw [actualPalmBulkSiteOperatorDegreeBound ρ _ hz _ m g h B hB,asepFiniteRangeTagMarkDegreeBound ρ z m g h B hB]
  simp

theorem asepFiniteRangeCylinderGeneratorDegreeBound (ρ:ℝ) (S:Finset Site) (hS:∀z∈S,z≠0)
    (p:Site→ℝ) (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (h:actualDegreeAtMost m g):
    actualDegreeAtMost (m+1) (asepFiniteRangeCylinderGenerator ρ S p V g):=by
  intro B hB
  unfold asepFiniteRangeCylinderGenerator
  apply Finset.sum_eq_zero
  intro z hz
  rw [asepFiniteRangeDirectionGeneratorDegreeBound ρ V z (hS z hz) m g h B hB,mul_zero]

theorem asepFiniteRangeTagMarkRowBound {ι:Type*} (I:Finset ι) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (z:Site)
    (f:ι→Finset Site→ℂ) (R:ℝ) (hf:actualCoefficientRowBound I f R):
    actualCoefficientRowBound I (fun i=>asepFiniteRangeTagMark ρ z (f i)) (4*R):=by
  unfold asepFiniteRangeTagMark actualCylinderPermutationDifference
  have h:=actualCoefficientRowBoundSub I (fun i=>actualCloudPermutation (asepFiniteRangePalmEquiv z) (f i)) f R R
      (actualCoefficientRowBoundPermutation I _ f R hf) hf
  have h':=actualCoefficientRowBoundVacancy I ρ hρ hρ1 (squeezeSite z) _ _ h
  convert h' using 1 <;> ring

#print axioms asepFiniteRangeTagMarkDegreeBound
#print axioms asepFiniteRangeDirectionGeneratorDegreeBound
#print axioms asepFiniteRangeCylinderGeneratorDegreeBound
#print axioms asepFiniteRangeTagMarkRowBound
end
end ASEPTwoPin
