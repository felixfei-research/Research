import ASEPActualPalmHilbertCylinderDerivative
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmConstructedHilbertSemigroup (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i):ActualPalmSuppliedSemigroup ρ p where
  P:=actualPalmHilbertSemigroupReal ρ hρ hρ1 p hp
  contract:=actualPalmHilbertSemigroupRealContract ρ hρ hρ1 p hp
  identity:=by
    intro f
    rw [actualPalmHilbertSemigroupRealEq ρ hρ hρ1 p hp 0 le_rfl,actualPalmHilbertSemigroupZero,ContinuousLinearMap.one_apply]
  semigroup:=by
    intro t u ht hu f
    rw [actualPalmHilbertSemigroupRealAdd ρ hρ hρ1 p hp t u ht hu,ContinuousLinearMap.mul_apply]
  strongContinuous:=actualPalmHilbertSemigroupRealStrongContinuous ρ hρ hρ1 p hp hpos
  cylinderFirstJump:=actualPalmHilbertCylinderDerivative ρ hρ hρ1 p hp hpos

theorem actualPalmReflectRateNonneg (p:Fin 4→ℝ) (hp:∀i,0≤p i):∀i,0≤actualPalmReflectRate p i:=by
  intro i
  unfold actualPalmReflectRate
  split_ifs <;> exact hp _

theorem actualPalmReflectRatePositiveSum (p:Fin 4→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i):
    0<∑i:Fin 4,actualPalmReflectRate p i:=by
  have h:=actualPalmReflectRateAbsSum p
  simp_rw [abs_of_nonneg (hp _),abs_of_nonneg (actualPalmReflectRateNonneg p hp _)] at h
  rw [h]
  exact hpos

theorem actualPalmConstructedBothCoreAndAdjoint (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i):
    let F:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 p hp hpos
    let R:=actualPalmConstructedHilbertSemigroup ρ hρ hρ1 (actualPalmReflectRate p)
      (actualPalmReflectRateNonneg p hp) (actualPalmReflectRatePositiveSum p hp hpos)
    (actualPalmCylinderGraph ρ p).topologicalClosure = actualPalmIntegralGeneratorGraph F.P F.strongContinuous ∧
    (actualPalmCylinderGraph ρ (actualPalmReflectRate p)).topologicalClosure = actualPalmIntegralGeneratorGraph R.P R.strongContinuous ∧
    (∀u v:GlobalCloudL2,HasDerivWithinAt (fun t=>R.P t u) v (Ici 0) 0 ↔
      ∀f g:GlobalCloudL2,HasDerivWithinAt (fun t=>F.P t f) g (Ici 0) 0→inner ℂ u g=inner ℂ v f):=by
  dsimp only
  exact actualPalmBothCoreAndHilbertAdjoint ρ hρ.le hρ1.le p _ _

#print axioms actualPalmConstructedHilbertSemigroup
#print axioms actualPalmConstructedBothCoreAndAdjoint
end
end ASEPTwoPin
