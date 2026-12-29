import ASEPFiniteRangeMarkedRawBracketProductMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedEnvCylinder (D:Finset Site) (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ):(asepFiniteRangeMarkedSupClosure D):=
  asepFiniteRangeMarkedSlice D univ (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g)

theorem asepFiniteRangeMarkedEnvCylinderEval (D:Finset Site) (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (u:(ASEPFiniteRangeMarkedState D)):
    (asepFiniteRangeMarkedEnvCylinder D ρ V g).1 u=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g u.1:=by
  change asepFiniteRangeMarkedSliceBounded D univ _ u=_
  rw [asepFiniteRangeMarkedSliceBoundedApply]
  simp only [mem_univ,if_true]
  rfl

theorem asepFiniteRangeMarkedEnvCylinderTaylor (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (t:ℝ) (ht:0≤t):
    let V1:=asepFiniteRangeCylinderSupport D V
    let g1:=asepFiniteRangeCylinderGenerator ρ D p V g
    let V2:=asepFiniteRangeCylinderSupport D V1
    let g2:=asepFiniteRangeCylinderGenerator ρ D p V1 g1
    ‖asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedEnvCylinder D ρ V g)-asepFiniteRangeMarkedEnvCylinder D ρ V g-
      (t:ℂ)•asepFiniteRangeMarkedEnvCylinder D ρ V1 g1‖≤actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) V2 g2*t^2/2:=by
  dsimp only
  rw [←Submodule.norm_coe]
  apply lp.norm_le_of_forall_le
  · exact div_nonneg (mul_nonneg ((norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ (Real.sqrt (ρ*(1-ρ))) _ _ (fun _=>false))) (sq_nonneg _)) (by norm_num)
  · intro u
    change ‖(asepFiniteRangeMarkedSupTime D p hp t (asepFiniteRangeMarkedEnvCylinder D ρ V g)).1 u-
      (asepFiniteRangeMarkedEnvCylinder D ρ V g).1 u-(t:ℂ)*(asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)).1 u‖≤_
    rw [asepFiniteRangeMarkedSupTimeNonneg D p hp t ht]
    unfold asepFiniteRangeMarkedEnvCylinder
    rw [asepFiniteRangeMarkedInfiniteEnvironment ρ hρ hρ1 D p hp t ht]
    change ‖(asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g)).1 u.1-
      (asepFiniteRangeMarkedEnvCylinder D ρ V g).1 u-(t:ℂ)*(asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)).1 u‖≤_
    rw [asepFiniteRangeMarkedEnvCylinderEval,asepFiniteRangeMarkedEnvCylinderEval,asepFiniteRangeCylinderGeneratorEval ρ hρ hρ1 D p V g hG]
    exact asepFiniteRangeInfiniteSupFirstJump ρ hρ hρ1 D p hp hpos _ V g hG rfl t ht u.1

#print axioms asepFiniteRangeMarkedEnvCylinderEval
#print axioms asepFiniteRangeMarkedEnvCylinderTaylor
end
end ASEPTwoPin
