import ASEPActualPalmMarkedCorrectedCylinderBracketMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedCorrectedCylinderDensity (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):ℝ:=
  let F:=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g
  ∑i:Fin 4,p i*((∑x∈actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i)),
    ‖F (actualPalmArrowUpdate (i,some x) η)-F η‖^2)+
    ((F (actualPalmArrowUpdate (i,none) η)-F η).re+
      (if actualPalmArrowGate (i,none) η=true then actualPalmMarkedAxisJumpWeight k i else 0))^2)

theorem actualPalmMarkedCorrectedCylinderDensityNonnegative (ρ:ℝ) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (η:Site→Bool):
    0≤actualPalmMarkedCorrectedCylinderDensity ρ p k V g η:=by
  unfold actualPalmMarkedCorrectedCylinderDensity
  exact Finset.sum_nonneg fun i _=>mul_nonneg (hp i) (add_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (sq_nonneg _))

theorem actualPalmMarkedCorrectedCylinderDensityExpansion (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (η:Site→Bool):
    actualPalmMarkedCorrectedCylinderDensity ρ p k V g η=
      (∑i:Fin 4,(actualPalmMarkedAxisJumpWeight k i)^2*actualPalmTagRateEnv p i η)+
      (∑i:Fin 4,2*actualPalmMarkedAxisJumpWeight k i*actualPalmTagGradientReal (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) p i η)+
      actualPalmMarkedCylinderBracketDensity ρ p V g η:=by
  unfold actualPalmMarkedCorrectedCylinderDensity actualPalmMarkedCylinderBracketDensity
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let F:=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g
  let w:=actualPalmMarkedAxisJumpWeight k i
  let x:ℂ:=F (actualPalmArrowUpdate (i,none) η)-F η
  have hx:x.im=0:=by unfold x;rw [Complex.sub_im,hR,hR,sub_self]
  have hnorm:‖x‖^2=x.re^2:=by rw [Complex.sq_norm,Complex.normSq_apply,hx];ring
  unfold actualPalmTagGradientReal actualPalmTagRateEnv actualPalmMarkedRate
  change p i*((∑x∈actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i)),‖F (actualPalmArrowUpdate (i,some x) η)-F η‖^2)+(x.re+(if actualPalmArrowGate (i,none) η=true then w else 0))^2)=
    w^2*(if actualPalmArrowGate (i,none) η=true then p i else 0)+2*w*(p i*x.re)+p i*((∑x∈actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i)),‖F (actualPalmArrowUpdate (i,some x) η)-F η‖^2)+‖x‖^2)
  rw [hnorm]
  by_cases h:actualPalmArrowGate (i,none) η=true
  · rw [if_pos h,if_pos h]
    ring
  · have hη:η (squeezeSite (actualPalmDirection (actualNearestTagKind i)))=true:=by
      simpa [actualPalmArrowGate,actualPalmTagGate] using h
    have hx0:x=0:=by unfold x; simp [actualPalmArrowUpdate,hη]
    rw [if_neg h,if_neg h,hx0,Complex.zero_re]
    ring

#print axioms actualPalmMarkedCorrectedCylinderDensityNonnegative
#print axioms actualPalmMarkedCorrectedCylinderDensityExpansion
end
end ASEPTwoPin
