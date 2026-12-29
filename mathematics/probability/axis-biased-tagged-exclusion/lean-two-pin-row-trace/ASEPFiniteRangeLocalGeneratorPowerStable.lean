import ASEPFiniteRangeArrowPoissonLocalTaylor
import ASEPActualPalmLocalGeneratorPowerStable
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def asepFiniteRangeCylinderIterate (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ):ℕ→Finset Site×(Finset Site→ℂ)
  | 0 => (V,g)
  | k+1 => let P:=asepFiniteRangeCylinderIterate ρ D p V g k
           (asepFiniteRangeCylinderSupport D P.1,asepFiniteRangeCylinderGenerator ρ D p P.1 P.2)

theorem asepFiniteRangeCylinderIterateSupport (ρ:ℝ) (D:Finset Site) (p:Site→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (k:ℕ):
    ∀B,¬B⊆(asepFiniteRangeCylinderIterate ρ D p V g k).1→(asepFiniteRangeCylinderIterate ρ D p V g k).2 B=0:=by
  induction k with
  | zero=>exact hG
  | succ k ih=>exact asepFiniteRangeCylinderGeneratorSupport ρ D p _ _ ih

theorem asepFiniteRangeLocalGeneratorCylinderExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ)
    (S:Site→Finset Site) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i∈D,actualPalmBulkAffectedSites V i⊆S i):
    let s:=Real.sqrt (ρ*(1-ρ))
    asepFiniteRangeLocalGeneratorLinear D p S (actualCylinderEval ρ s V g)=
      actualCylinderEval ρ s (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g):=by
  funext η
  change asepFiniteRangeFiniteArrowSum D p S _ η-(asepFiniteRangeFiniteArrowRate D p S:ℂ)*actualCylinderEval ρ _ V g η=_
  rw [asepFiniteRangeFiniteArrowGeneratorExact ρ hρ hρ1 D p S V g hG hS η,asepFiniteRangeCylinderGeneratorEval ρ hρ hρ1 D p V g hG η]

theorem asepFiniteRangeLocalGeneratorPowerStable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ)
    (S:Site→Finset Site) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (k:ℕ)
    (hS:∀j<k,∀i∈D,actualPalmBulkAffectedSites (asepFiniteRangeCylinderIterate ρ D p V g j).1 i⊆S i):
    let s:=Real.sqrt (ρ*(1-ρ))
    (asepFiniteRangeLocalGeneratorLinear D p S ^ k) (actualCylinderEval ρ s V g)=
      actualCylinderEval ρ s (asepFiniteRangeCylinderIterate ρ D p V g k).1 (asepFiniteRangeCylinderIterate ρ D p V g k).2:=by
  dsimp only
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [pow_succ',Module.End.mul_apply,ih (fun j hj=>hS j (by omega))]
    exact asepFiniteRangeLocalGeneratorCylinderExact ρ hρ hρ1 D p S _ _
      (asepFiniteRangeCylinderIterateSupport ρ D p V g hG k) (hS k (by omega))

#print axioms asepFiniteRangeCylinderIterateSupport
#print axioms asepFiniteRangeLocalGeneratorCylinderExact
#print axioms asepFiniteRangeLocalGeneratorPowerStable
end
end ASEPTwoPin
