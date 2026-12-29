import ASEPFiniteRangeMarkedWeightedCorrectedCylinderBracketMartingale
import ASEPActualPalmMarkedCorrectedCylinderDensity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedWeightedCorrectedCylinderDensity (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):ℝ:=
  let F:=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g
  ∑i:{z:Site // z∈D},p i*((∑x∈actualPalmBulkAffectedSites V i.val,
    ‖F (asepFiniteRangeArrowUpdate (i.val,some x) η)-F η‖^2)+
    ((F (asepFiniteRangeArrowUpdate (i.val,none) η)-F η).re+
      (if asepFiniteRangeArrowGate (i.val,none) η=true then asepFiniteRangeMarkedWeightedJumpWeight D k i else 0))^2)

theorem asepFiniteRangeMarkedWeightedCorrectedCylinderDensityNonnegative (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (hp:∀i,0≤p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):
    0≤asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g η:=by
  unfold asepFiniteRangeMarkedWeightedCorrectedCylinderDensity
  exact Finset.sum_nonneg fun i _=>mul_nonneg (hp i) (add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))

theorem asepFiniteRangeMarkedWeightedCorrectedCylinderDensityExpansion (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:Site→Bool):
    asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g η=
      (∑i:{z:Site // z∈D},(asepFiniteRangeMarkedWeightedJumpWeight D k i)^2*asepFiniteRangeTagRateEnv D p i η)+
      (∑i:{z:Site // z∈D},2*asepFiniteRangeMarkedWeightedJumpWeight D k i*asepFiniteRangeTagGradientReal D (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) p i η)+
      asepFiniteRangeMarkedCylinderBracketDensity D ρ p V g η:=by
  unfold asepFiniteRangeMarkedWeightedCorrectedCylinderDensity asepFiniteRangeMarkedCylinderBracketDensity
  rw [←Finset.sum_attach (s:=D),Finset.attach_eq_univ]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let F:=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g
  let w:=asepFiniteRangeMarkedWeightedJumpWeight D k i
  let x:ℂ:=F (asepFiniteRangeArrowUpdate (i.val,none) η)-F η
  have hx:x.im=0:=by unfold x;rw [Complex.sub_im,hR,hR,sub_self]
  have hnorm:‖x‖^2=x.re^2:=by rw [Complex.sq_norm,Complex.normSq_apply,hx];ring
  unfold asepFiniteRangeTagGradientReal asepFiniteRangeTagRateEnv asepFiniteRangeMarkedRate
  change p i*((∑x∈actualPalmBulkAffectedSites V i.val,‖F (asepFiniteRangeArrowUpdate (i.val,some x) η)-F η‖^2)+(x.re+(if asepFiniteRangeArrowGate (i.val,none) η=true then w else 0))^2)=
    w^2*(if asepFiniteRangeArrowGate (i.val,none) η=true then p i else 0)+2*w*(p i*x.re)+p i*((∑x∈actualPalmBulkAffectedSites V i.val,‖F (asepFiniteRangeArrowUpdate (i.val,some x) η)-F η‖^2)+‖x‖^2)
  rw [hnorm]
  by_cases h:asepFiniteRangeArrowGate (i.val,none) η=true
  · rw [if_pos h,if_pos h]
    ring
  · have hη:η (squeezeSite i.val)=true:=by
      simpa [asepFiniteRangeArrowGate] using h
    have hx0:x=0:=by unfold x; simp [asepFiniteRangeArrowUpdate,h]
    rw [if_neg h,if_neg h,hx0,Complex.zero_re]
    ring

#print axioms asepFiniteRangeMarkedWeightedCorrectedCylinderDensityNonnegative
#print axioms asepFiniteRangeMarkedWeightedCorrectedCylinderDensityExpansion
end
end ASEPTwoPin
