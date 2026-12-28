import ASEPActualPalmInfiniteSupStrongContinuity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmUnitCoeff (B:Finset Site):ℂ:=if B=∅ then 1 else 0

theorem actualPalmUnitCoeffSupport:∀B,¬B⊆(∅:Finset Site)→actualPalmUnitCoeff B=0:=by
  intro B hB
  simp [actualPalmUnitCoeff,show B≠∅ by intro h;exact hB (h ▸ Finset.Subset.refl _)]

theorem actualPalmUnitCoeffEval (ρ s:ℝ) (η:Site→Bool):
    actualCylinderEval ρ s ∅ actualPalmUnitCoeff η=1:=by
  simp [actualCylinderEval,actualPalmUnitCoeff]

theorem actualPalmReflectedGeneratorUnitZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ):
    actualPalmCylinderReflectedGenerator ρ p ∅ actualPalmUnitCoeff=0:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  have hs:0<s:=Real.sqrt_pos.2 (mul_pos hρ (by linarith))
  have hχ:s^2=ρ*(1-ρ):=Real.sq_sqrt (mul_nonneg hρ.le (by linarith))
  apply actualCylinderEvalInjective ρ s hs hχ (actualPalmReflectedCylinderSupport ∅) _ _
    (actualPalmReflectedGeneratorSupport ρ p ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport) (by simp)
  intro η
  rw [actualPalmReflectedGeneratorEval ρ hρ hρ1 p ∅ actualPalmUnitCoeff actualPalmUnitCoeffSupport η]
  unfold actualPalmPhysicalReflectedGenerator actualPalmPhysicalDirectionGenerator
  simp [actualPalmBulkPhysicalSiteIncrement,actualPalmTaggedPhysicalIncrement,actualCylinderEval]

theorem actualPalmGeneratorEmptyCoeffZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    actualPalmCylinderGenerator ρ p V g ∅=0:=by
  have h:=actualPalmCylinderGeneratorAdjoint ρ p ∅ V actualPalmUnitCoeff g actualPalmUnitCoeffSupport hG
  rw [actualPalmReflectedGeneratorUnitZero ρ hρ hρ1 p] at h
  unfold actualCylinderCoefficientInner at h
  rw [tsum_eq_single ∅] at h
  · simpa [actualPalmUnitCoeff] using h
  · intro B hB
    simp [actualPalmUnitCoeff,hB]

#print axioms actualPalmReflectedGeneratorUnitZero
#print axioms actualPalmGeneratorEmptyCoeffZero
end
end ASEPTwoPin
