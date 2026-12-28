import ASEPActualPalmArrowSecondCylinderIdentity
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmCutoffUniformFirstJump (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (S:Fin 4→Finset Site) (hR:0<actualPalmFiniteArrowRate p S)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i,actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))⊆S i)
    (hS2:∀i,actualPalmBulkAffectedSites (actualPalmCylinderSupport V) (actualPalmDirection (actualNearestTagKind i))⊆S i)
    (t:ℝ) (ht:0≤t) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let V1:=actualPalmCylinderSupport V
    let g1:=actualPalmCylinderGenerator ρ p V g
    let V2:=actualPalmCylinderSupport V1
    let g2:=actualPalmCylinderGenerator ρ p V1 g1
    ‖actualPalmFiniteArrowPoisson p S F t η-F η-(t:ℂ)*actualPalmPhysicalCylinderGenerator ρ s p V g η‖≤
      actualPalmCylinderUniformBound ρ s V2 g2*t^2/2:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let V1:=actualPalmCylinderSupport V
  let g1:=actualPalmCylinderGenerator ρ p V g
  let V2:=actualPalmCylinderSupport V1
  let g2:=actualPalmCylinderGenerator ρ p V1 g1
  let M2:=actualPalmCylinderUniformBound ρ s V2 g2
  let R:=actualPalmFiniteArrowRate p S
  have hn:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  have hd2:∀ζ,‖actualPalmArrowStepDifference p S (actualPalmArrowStepDifference p S F) ζ‖≤R⁻¹^2*M2:=by
    intro ζ
    rw [actualPalmFiniteArrowSecondDifferenceCylinder ρ hρ hρ1 p S hR V g hG hS hS2,norm_mul,norm_pow,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (actualPalmCylinderUniformBoundEval ρ s V2 g2 ζ) (sq_nonneg _)
  have H:=actualPalmNormalizedPoissonSecondDifferenceBound p hp S hR F _ (R⁻¹^2*M2)
    (actualPalmCylinderUniformBoundEval ρ s V g) hd2 t ht η
  have hd:(t:ℂ)*actualPalmPhysicalCylinderGenerator ρ s p V g η=((R*t:ℝ):ℂ)*actualPalmArrowStepDifference p S F η:=by
    rw [actualPalmFiniteArrowDifferenceCylinder ρ hρ hρ1 p S hR V g hG hS]
    dsimp only
    rw [actualPalmCylinderGeneratorEval ρ hρ hρ1 p V g hG η]
    push_cast
    change (t:ℂ)*actualPalmPhysicalCylinderGenerator ρ s p V g η=(R:ℂ)*(t:ℂ)*((R:ℂ)⁻¹*actualPalmPhysicalCylinderGenerator ρ s p V g η)
    field_simp
  rw [hd]
  exact H.trans_eq (by change R⁻¹^2*M2*(R*t)^2/2=M2*t^2/2;field_simp [show R≠0 from hR.ne'])

#print axioms actualPalmCutoffUniformFirstJump
end
end ASEPTwoPin
