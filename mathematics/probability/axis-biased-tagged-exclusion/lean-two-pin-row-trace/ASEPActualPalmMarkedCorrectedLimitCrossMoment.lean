import ASEPActualPalmRealL2CovarianceTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedCorrectedLimitCrossMoment (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k l:Fin 2)
    (V W:ℕ→Finset Site) (g h:ℕ→Finset Site→ℂ)
    (hg:∀n B,¬B⊆V n→g n B=0) (hh:∀n B,¬B⊆W n→h n B=0)
    (hRg:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hRh:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (W n) (h n) η).im=0)
    (u v:ActualPalmArrowL2)
    (hu:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hv:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (W n) (h n) (hh n))) atTop (𝓝 v))
    (T:NNReal) (M N:ActualPalmMarkedRealTimePath→ℝ)
    (hM:MemLp M 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp))
    (hN:MemLp N 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp))
    (hX:Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 (hM.toLp M)))
    (hY:Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (W n) (h n) T) atTop (𝓝 (hN.toLp N))):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    (∫a,(actualPalmMarkedAxisRawMartingale p k T a+M a)*(actualPalmMarkedAxisRawMartingale p l T a+N a) ∂μ)=
      (T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k+u) (actualPalmRawTagArrowField ρ p l+v)).re:=by
  intro μ
  have hA:=actualPalmMarkedAxisRawMartingaleL2 ρ hρ hρ1 p hp hpos k T
  have hB:=actualPalmMarkedAxisRawMartingaleL2 ρ hρ hρ1 p hp hpos l T
  have H:=actualPalmMarkedCorrectedLimitCrossCovariance ρ hρ hρ1 p hp hpos k l V W g h hg hh hRg hRh u v hu hv T
    (hM.toLp M) (hN.toLp N) hX hY
  unfold actualPalmMarkedAxisRawMartingaleL2Vector at H
  rw [←MemLp.toLp_add hA hM,←MemLp.toLp_add hB hN,actualPalmRealL2InnerIntegral] at H
  exact H
#print axioms actualPalmMarkedCorrectedLimitCrossMoment
end
end ASEPTwoPin
