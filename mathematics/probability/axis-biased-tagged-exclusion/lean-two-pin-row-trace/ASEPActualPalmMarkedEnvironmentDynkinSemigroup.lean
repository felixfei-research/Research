import ASEPActualPalmMarkedRawBracketScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedEnvCylinder (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ):actualPalmMarkedSupClosure:=
  actualPalmMarkedSlice univ (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g)

theorem actualPalmMarkedEnvCylinderEval (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (u:ActualPalmMarkedState):
    (actualPalmMarkedEnvCylinder ρ V g).1 u=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g u.1:=by
  change actualPalmMarkedSliceBounded univ _ u=_
  rw [actualPalmMarkedSliceBoundedApply]
  simp only [mem_univ,if_true]
  rfl

theorem actualPalmMarkedEnvCylinderTaylor (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (t:ℝ) (ht:0≤t):
    let V1:=actualPalmCylinderSupport V
    let g1:=actualPalmCylinderGenerator ρ p V g
    let V2:=actualPalmCylinderSupport V1
    let g2:=actualPalmCylinderGenerator ρ p V1 g1
    ‖actualPalmMarkedSupTime p hp t (actualPalmMarkedEnvCylinder ρ V g)-actualPalmMarkedEnvCylinder ρ V g-
      (t:ℂ)•actualPalmMarkedEnvCylinder ρ V1 g1‖≤actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) V2 g2*t^2/2:=by
  dsimp only
  rw [←Submodule.norm_coe]
  apply lp.norm_le_of_forall_le
  · exact div_nonneg (mul_nonneg ((norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ (Real.sqrt (ρ*(1-ρ))) _ _ (fun _=>false))) (sq_nonneg _)) (by norm_num)
  · intro u
    change ‖(actualPalmMarkedSupTime p hp t (actualPalmMarkedEnvCylinder ρ V g)).1 u-
      (actualPalmMarkedEnvCylinder ρ V g).1 u-(t:ℂ)*(actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)).1 u‖≤_
    rw [actualPalmMarkedSupTimeNonneg p hp t ht]
    unfold actualPalmMarkedEnvCylinder
    rw [actualPalmMarkedInfiniteEnvironment ρ hρ hρ1 p hp t ht]
    change ‖(actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g)).1 u.1-
      (actualPalmMarkedEnvCylinder ρ V g).1 u-(t:ℂ)*(actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)).1 u‖≤_
    rw [actualPalmMarkedEnvCylinderEval,actualPalmMarkedEnvCylinderEval,actualPalmCylinderGeneratorEval ρ hρ hρ1 p V g hG]
    exact actualPalmInfiniteSupFirstJump ρ hρ hρ1 p hp hpos _ V g hG rfl t ht u.1

#print axioms actualPalmMarkedEnvCylinderEval
#print axioms actualPalmMarkedEnvCylinderTaylor
end
end ASEPTwoPin
