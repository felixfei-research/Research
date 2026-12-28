import ASEPActualPalmPoissonSecondDifferenceBound
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmFiniteArrowDifferenceCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (S:Fin 4→Finset Site)
    (hR:0<actualPalmFiniteArrowRate p S)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆S i):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualPalmArrowStepDifference p S (actualCylinderEval ρ s V g)=
      fun η=>(actualPalmFiniteArrowRate p S:ℂ)⁻¹*
        actualCylinderEval ρ s (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g) η:=by
  dsimp only
  funext η
  rw [actualPalmCylinderGeneratorEval ρ hρ hρ1 p V g hG η,←actualPalmFiniteArrowGeneratorExact ρ hρ hρ1 p S V g hG hS η]
  unfold actualPalmArrowStepDifference actualPalmFiniteArrowStep
  dsimp only [Pi.sub_apply]
  have hn:(actualPalmFiniteArrowRate p S:ℂ)≠0:=by exact_mod_cast hR.ne'
  field_simp

theorem actualPalmArrowStepDifferenceScale (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:(Site→Bool)→ℂ) (c:ℂ):
    actualPalmArrowStepDifference p S (fun η=>c*F η)=fun η=>c*actualPalmArrowStepDifference p S F η:=by
  unfold actualPalmArrowStepDifference
  rw [actualPalmFiniteArrowStepScale]
  funext η
  simp [mul_sub]

theorem actualPalmFiniteArrowSecondDifferenceCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (S:Fin 4→Finset Site)
    (hR:0<actualPalmFiniteArrowRate p S)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆S i)
    (hS2:∀i,actualPalmBulkAffectedSites (actualPalmCylinderSupport V) (actualPalmDirection (actualNearestTagKind i))⊆S i):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualPalmArrowStepDifference p S (actualPalmArrowStepDifference p S (actualCylinderEval ρ s V g))=
      fun η=>(actualPalmFiniteArrowRate p S:ℂ)⁻¹^2*
        actualCylinderEval ρ s (actualPalmCylinderSupport (actualPalmCylinderSupport V))
          (actualPalmCylinderGenerator ρ p (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)) η:=by
  dsimp only
  rw [actualPalmFiniteArrowDifferenceCylinder ρ hρ hρ1 p S hR V g hG hS,actualPalmArrowStepDifferenceScale,
    actualPalmFiniteArrowDifferenceCylinder ρ hρ hρ1 p S hR _ _ (actualPalmCylinderGeneratorSupport ρ p V g hG) hS2]
  funext η
  ring

#print axioms actualPalmFiniteArrowDifferenceCylinder
#print axioms actualPalmArrowStepDifferenceScale
#print axioms actualPalmFiniteArrowSecondDifferenceCylinder
end
end ASEPTwoPin
