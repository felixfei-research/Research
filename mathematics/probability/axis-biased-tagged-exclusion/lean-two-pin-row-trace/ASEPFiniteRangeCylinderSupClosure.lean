import ASEPFiniteRangeFiniteArrowSupport
import ASEPActualPalmCylinderSupClosure
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeBoundedArrowCylinder (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSubmodule):
    asepFiniteRangeBoundedArrow D p hp S F∈actualPalmCylinderSubmodule:=by
  obtain ⟨V,hV⟩:=hF
  refine ⟨asepFiniteRangeFiniteArrowSupport D S V,?_⟩
  rw [asepFiniteRangeBoundedArrowApply]
  exact asepFiniteRangeFiniteArrowSumSupport D p S V F hV

theorem asepFiniteRangeBoundedArrowPowerCylinder (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (F:ActualPalmBoundedObservable) (hF:F∈actualPalmCylinderSubmodule) (k:ℕ):
    ((asepFiniteRangeBoundedArrow D p hp S)^k) F∈actualPalmCylinderSubmodule:=by
  induction k with
  | zero=>exact hF
  | succ k ih=>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact asepFiniteRangeBoundedArrowCylinder D p hp S _ ih

theorem asepFiniteRangeBoundedFiniteSemigroupContract (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (S:Site→Finset Site)
    (t:ℝ) (ht:0≤t) (F:ActualPalmBoundedObservable):
    ‖asepFiniteRangeBoundedFiniteSemigroup D p hp S t F‖≤‖F‖:=by
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro η
  rw [asepFiniteRangeBoundedFiniteSemigroupApply]
  exact asepFiniteRangeFiniteArrowPoissonContract D p hp S F ‖F‖ (lp.norm_apply_le_norm (by simp) F) t ht η

#print axioms asepFiniteRangeBoundedArrowPowerCylinder
#print axioms asepFiniteRangeBoundedFiniteSemigroupContract
end
end ASEPTwoPin
