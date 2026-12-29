import ASEPFiniteRangePoissonSecondDifferenceBound
import ASEPActualPalmArrowSecondCylinderIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeFiniteArrowDifferenceCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site)
    (hR:0<asepFiniteRangeFiniteArrowRate D p S)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i∈D,actualPalmBulkAffectedSites V i⊆S i):
    let s:=Real.sqrt (ρ*(1-ρ))
    asepFiniteRangeArrowStepDifference D p S (actualCylinderEval ρ s V g)=
      fun η=>(asepFiniteRangeFiniteArrowRate D p S:ℂ)⁻¹*
        actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g) η:=by
  dsimp only
  funext η
  rw [asepFiniteRangeCylinderGeneratorEval ρ hρ hρ1 D p V g hG η,←asepFiniteRangeFiniteArrowGeneratorExact ρ hρ hρ1 D p S V g hG hS η]
  unfold asepFiniteRangeArrowStepDifference asepFiniteRangeFiniteArrowStep
  dsimp only [Pi.sub_apply]
  have hn:(asepFiniteRangeFiniteArrowRate D p S:ℂ)≠0:=by exact_mod_cast hR.ne'
  field_simp

theorem asepFiniteRangeArrowStepDifferenceScale (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:(Site→Bool)→ℂ) (c:ℂ):
    asepFiniteRangeArrowStepDifference D p S (fun η=>c*F η)=fun η=>c*asepFiniteRangeArrowStepDifference D p S F η:=by
  unfold asepFiniteRangeArrowStepDifference
  rw [asepFiniteRangeFiniteArrowStepScale]
  funext η
  simp [mul_sub]

theorem asepFiniteRangeFiniteArrowSecondDifferenceCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site)
    (hR:0<asepFiniteRangeFiniteArrowRate D p S)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i∈D,actualPalmBulkAffectedSites V i⊆S i)
    (hS2:∀i∈D,actualPalmBulkAffectedSites (asepFiniteRangeCylinderSupport D V) i⊆S i):
    let s:=Real.sqrt (ρ*(1-ρ))
    asepFiniteRangeArrowStepDifference D p S (asepFiniteRangeArrowStepDifference D p S (actualCylinderEval ρ s V g))=
      fun η=>(asepFiniteRangeFiniteArrowRate D p S:ℂ)⁻¹^2*
        actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D (asepFiniteRangeCylinderSupport D V))
          (asepFiniteRangeCylinderGenerator ρ D p (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)) η:=by
  dsimp only
  rw [asepFiniteRangeFiniteArrowDifferenceCylinder ρ hρ hρ1 D p S hR V g hG hS,asepFiniteRangeArrowStepDifferenceScale,
    asepFiniteRangeFiniteArrowDifferenceCylinder ρ hρ hρ1 D p S hR _ _ (asepFiniteRangeCylinderGeneratorSupport ρ D p V g hG) hS2]
  funext η
  ring

#print axioms asepFiniteRangeFiniteArrowDifferenceCylinder
#print axioms asepFiniteRangeArrowStepDifferenceScale
#print axioms asepFiniteRangeFiniteArrowSecondDifferenceCylinder
end
end ASEPTwoPin
