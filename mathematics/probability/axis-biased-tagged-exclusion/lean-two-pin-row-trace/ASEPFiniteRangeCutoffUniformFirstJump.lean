import ASEPFiniteRangeArrowSecondCylinderIdentity
import ASEPActualPalmCutoffUniformFirstJump
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeCutoffUniformFirstJump (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (S:Site→Finset Site) (hR:0<asepFiniteRangeFiniteArrowRate D p S)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (hS:∀i∈D,actualPalmBulkAffectedSites V i⊆S i)
    (hS2:∀i∈D,actualPalmBulkAffectedSites (asepFiniteRangeCylinderSupport D V) i⊆S i)
    (t:ℝ) (ht:0≤t) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let V1:=asepFiniteRangeCylinderSupport D V
    let g1:=asepFiniteRangeCylinderGenerator ρ D p V g
    let V2:=asepFiniteRangeCylinderSupport D V1
    let g2:=asepFiniteRangeCylinderGenerator ρ D p V1 g1
    ‖asepFiniteRangeFiniteArrowPoisson D p S F t η-F η-(t:ℂ)*asepFiniteRangePhysicalCylinderGenerator ρ s D p V g η‖≤
      actualPalmCylinderUniformBound ρ s V2 g2*t^2/2:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let V1:=asepFiniteRangeCylinderSupport D V
  let g1:=asepFiniteRangeCylinderGenerator ρ D p V g
  let V2:=asepFiniteRangeCylinderSupport D V1
  let g2:=asepFiniteRangeCylinderGenerator ρ D p V1 g1
  let M2:=actualPalmCylinderUniformBound ρ s V2 g2
  let R:=asepFiniteRangeFiniteArrowRate D p S
  have hn:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  have hd2:∀ζ,‖asepFiniteRangeArrowStepDifference D p S (asepFiniteRangeArrowStepDifference D p S F) ζ‖≤R⁻¹^2*M2:=by
    intro ζ
    rw [asepFiniteRangeFiniteArrowSecondDifferenceCylinder ρ hρ hρ1 D p S hR V g hG hS hS2,norm_mul,norm_pow,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (actualPalmCylinderUniformBoundEval ρ s V2 g2 ζ) (sq_nonneg _)
  have H:=asepFiniteRangeNormalizedPoissonSecondDifferenceBound D p hp S hR F _ (R⁻¹^2*M2)
    (actualPalmCylinderUniformBoundEval ρ s V g) hd2 t ht η
  have hd:(t:ℂ)*asepFiniteRangePhysicalCylinderGenerator ρ s D p V g η=((R*t:ℝ):ℂ)*asepFiniteRangeArrowStepDifference D p S F η:=by
    rw [asepFiniteRangeFiniteArrowDifferenceCylinder ρ hρ hρ1 D p S hR V g hG hS]
    dsimp only
    rw [asepFiniteRangeCylinderGeneratorEval ρ hρ hρ1 D p V g hG η]
    push_cast
    change (t:ℂ)*asepFiniteRangePhysicalCylinderGenerator ρ s D p V g η=(R:ℂ)*(t:ℂ)*((R:ℂ)⁻¹*asepFiniteRangePhysicalCylinderGenerator ρ s D p V g η)
    field_simp
  rw [hd]
  exact H.trans_eq (by change R⁻¹^2*M2*(R*t)^2/2=M2*t^2/2;field_simp [show R≠0 from hR.ne'])

#print axioms asepFiniteRangeCutoffUniformFirstJump
end
end ASEPTwoPin
