import ASEPActualPalmPoissonFirstJumpUniform
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmCylinderUniformBound (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ):ℝ:=
  ∑m:({z:Site//z∈V})→Bool,‖actualCylinderEval ρ s V g (actualCylinderMaskExtend V m)‖

theorem actualPalmCylinderUniformBoundEval (ρ s:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):
    ‖actualCylinderEval ρ s V g η‖≤actualPalmCylinderUniformBound ρ s V g:=by
  let m:({z:Site//z∈V})→Bool:=fun z=>η z.1
  have h:actualCylinderEval ρ s V g η=actualCylinderEval ρ s V g (actualCylinderMaskExtend V m):=by
    apply actualCylinderEvalSupportCongr
    intro z hz
    simp [actualCylinderMaskExtend,hz,m]
  rw [h]
  unfold actualPalmCylinderUniformBound
  exact Finset.single_le_sum (f:=fun m:({z:Site//z∈V})→Bool=>‖actualCylinderEval ρ s V g (actualCylinderMaskExtend V m)‖) (fun m _=>norm_nonneg _) (Finset.mem_univ m)

theorem actualPalmCylinderFiniteFirstJumpUniform (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (S:Fin 4→Finset Site) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆S i) (t:ℝ) (ht:0≤t) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    ‖actualPalmFiniteArrowPoisson p S F t η-F η-
      (t:ℂ)*actualPalmPhysicalCylinderGenerator ρ s p V g η‖≤
      3*actualPalmCylinderUniformBound ρ s V g*(actualPalmFiniteArrowRate p S*t)^2:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  rw [←actualPalmFiniteArrowGeneratorExact ρ hρ hρ1 p S V g hG hS η]
  exact actualPalmFiniteArrowPoissonFirstJumpUniform p hp S F _ (actualPalmCylinderUniformBoundEval ρ s V g) t ht η

#print axioms actualPalmCylinderUniformBoundEval
#print axioms actualPalmCylinderFiniteFirstJumpUniform
end
end ASEPTwoPin
