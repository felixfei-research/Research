import ASEPActualPalmMarkedCylinderCrossArrowCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedCorrectedCrossArrowCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k l:Fin 2)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T:NNReal):
    let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
    let q:=actualPalmMarkedCylinderGraphVector ρ p V g hg
    let r:=actualPalmMarkedCylinderGraphVector ρ p W h hh
    inner ℝ (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T+
      actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos V g T)
      (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos l T+
      actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos W h T)=
      (T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k+G q) (actualPalmRawTagArrowField ρ p l+G r)).re:=by
  intro G q r
  rw [inner_add_left,inner_add_right,inner_add_right,inner_add_left,inner_add_right,inner_add_right]
  rw [actualPalmMarkedRawAxisL2ArrowCovariance ρ hρ hρ1 p hp hpos k l T,
    actualPalmMarkedAxisCylinderL2ArrowInner ρ hρ hρ1 p hp hpos k W h hh hRh T,
    actualPalmMarkedCylinderCrossArrowCovariance ρ hρ hρ1 p hp hpos V W g h hg hh hRg hRh T]
  rw [real_inner_comm (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos l T) _,
    actualPalmMarkedAxisCylinderL2ArrowInner ρ hρ hρ1 p hp hpos l V g hg hRg T]
  have he:(inner ℂ (G q) (actualPalmRawTagArrowField ρ p l)).re=
      (inner ℂ (actualPalmRawTagArrowField ρ p l) (G q)).re:=by
    rw [←inner_conj_symm (G q) (actualPalmRawTagArrowField ρ p l),Complex.conj_re]
  simp only [Complex.add_re,he]
  ring

#print axioms actualPalmMarkedCorrectedCrossArrowCovariance
end
end ASEPTwoPin
