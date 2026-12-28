import ASEPActualPalmLocalGeneratorFactorialSup
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCylinderEvalObservableSupport (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ):
    actualPalmObservableSupport V (actualCylinderEval ρ s V g):=
  fun η ξ h=>actualCylinderEvalSupportCongr ρ s V g η ξ h

theorem actualPalmLocalGeneratorCylinderExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (S:Fin 4→Finset Site) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆S i):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualPalmLocalGeneratorLinear p S (actualCylinderEval ρ s V g)=
      actualCylinderEval ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g):=by
  funext η
  change actualPalmFiniteArrowSum p S _ η-(actualPalmFiniteArrowRate p S:ℂ)*actualCylinderEval ρ _ V g η=_
  rw [actualPalmFiniteArrowGeneratorExact ρ hρ hρ1 p S V g hG hS η,actualPalmCylinderGeneratorEval ρ hρ hρ1 p V g hG η]

theorem actualPalmLocalGeneratorPowerStable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (S:Fin 4→Finset Site) (V:Finset Site) (m:ℕ) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hm:actualDegreeAtMost m g) (k:ℕ)
    (hS:∀j<k,∀i,actualPalmBulkAffectedSites (actualPalmCylinderIterate ρ p V g j).1
      (actualPalmDirection (actualNearestTagKind i))⊆S i):
    let s:=Real.sqrt (ρ*(1-ρ))
    (actualPalmLocalGeneratorLinear p S ^ k) (actualCylinderEval ρ s V g)=
      actualCylinderEval ρ s (actualPalmCylinderIterate ρ p V g k).1 (actualPalmCylinderIterate ρ p V g k).2:=by
  dsimp only
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [pow_succ',Module.End.mul_apply,ih (fun j hj=>hS j (by omega))]
    exact actualPalmLocalGeneratorCylinderExact ρ hρ hρ1 p S _ _
      (actualPalmCylinderIterateSupportDegree ρ p V m g hG hm k).1 (hS k (by omega))

#print axioms actualPalmCylinderEvalObservableSupport
#print axioms actualPalmLocalGeneratorCylinderExact
#print axioms actualPalmLocalGeneratorPowerStable
end
end ASEPTwoPin
