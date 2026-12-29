import ASEPFiniteRangeMarkedCylinderCrossArrowCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedCorrectedCrossArrowCovariance (D:Finset Site) (hD0:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k l:Fin 2)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T:NNReal):
    let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD0 p hp hpos
    let q:=asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg
    let r:=asepFiniteRangeMarkedCylinderGraphVector D ρ p W h hh
    inner ℝ (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T+
      asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos V g T)
      (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos l T+
      asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos W h T)=
      (T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p k+G q) (asepFiniteRangeRawTagArrowField ρ D p l+G r)).re:=by
  intro G q r
  rw [inner_add_left,inner_add_right,inner_add_right,inner_add_left,inner_add_right,inner_add_right]
  rw [asepFiniteRangeMarkedRawAxisL2ArrowCovariance D hD0 ρ hρ hρ1 p hp hpos k l T,
    asepFiniteRangeMarkedAxisCylinderL2ArrowInner D hD0 ρ hρ hρ1 p hp hpos k W h hh hRh T,
    asepFiniteRangeMarkedCylinderCrossArrowCovariance D hD0 ρ hρ hρ1 p hp hpos V W g h hg hh hRg hRh T]
  rw [real_inner_comm (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos l T) _,
    asepFiniteRangeMarkedAxisCylinderL2ArrowInner D hD0 ρ hρ hρ1 p hp hpos l V g hg hRg T]
  have he:(inner ℂ (G q) (asepFiniteRangeRawTagArrowField ρ D p l)).re=
      (inner ℂ (asepFiniteRangeRawTagArrowField ρ D p l) (G q)).re:=by
    rw [←inner_conj_symm (G q) (asepFiniteRangeRawTagArrowField ρ D p l),Complex.conj_re]
  simp only [Complex.add_re,he]
  ring

#print axioms asepFiniteRangeMarkedCorrectedCrossArrowCovariance
end
end ASEPTwoPin
