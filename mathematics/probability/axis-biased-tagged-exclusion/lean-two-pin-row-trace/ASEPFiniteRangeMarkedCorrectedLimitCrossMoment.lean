import ASEPActualPalmRealL2CovarianceTransfer
import ASEPFiniteRangeMarkedCorrectedLimitCrossCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedCorrectedLimitCrossMoment (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k l:Fin 2)
    (V W:ℕ→Finset Site) (g h:ℕ→Finset Site→ℂ)
    (hg:∀n B,¬B⊆V n→g n B=0) (hh:∀n B,¬B⊆W n→h n B=0)
    (hRg:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hRh:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (W n) (h n) η).im=0)
    (u v:(ASEPFiniteRangeArrowL2 D))
    (hu:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hv:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (W n) (h n) (hh n))) atTop (𝓝 v))
    (T:NNReal) (M N:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hM:MemLp M 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp))
    (hN:MemLp N 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp))
    (hX:Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 (hM.toLp M)))
    (hY:Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (W n) (h n) T) atTop (𝓝 (hN.toLp N))):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    (∫a,(asepFiniteRangeMarkedAxisRawMartingale D p k T a+M a)*(asepFiniteRangeMarkedAxisRawMartingale D p l T a+N a) ∂μ)=
      (T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p k+u) (asepFiniteRangeRawTagArrowField ρ D p l+v)).re:=by
  intro μ
  have hA:=asepFiniteRangeMarkedAxisRawMartingaleL2 D ρ hρ hρ1 p hp hpos k T
  have hB:=asepFiniteRangeMarkedAxisRawMartingaleL2 D ρ hρ hρ1 p hp hpos l T
  have H:=asepFiniteRangeMarkedCorrectedLimitCrossCovariance D hD ρ hρ hρ1 p hp hpos k l V W g h hg hh hRg hRh u v hu hv T
    (hM.toLp M) (hN.toLp N) hX hY
  unfold asepFiniteRangeMarkedAxisRawMartingaleL2Vector at H
  rw [←MemLp.toLp_add hA hM,←MemLp.toLp_add hB hN,actualPalmRealL2InnerIntegral] at H
  exact H
#print axioms asepFiniteRangeMarkedCorrectedLimitCrossMoment
end
end ASEPTwoPin
