import ASEPActualPalmMarkedCorrectedCrossArrowCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedCorrectedLimitCrossCovariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k l:Fin 2)
    (V W:ℕ→Finset Site) (g h:ℕ→Finset Site→ℂ)
    (hg:∀n B,¬B⊆V n→g n B=0) (hh:∀n B,¬B⊆W n→h n B=0)
    (hRg:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hRh:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (W n) (h n) η).im=0)
    (u v:ActualPalmArrowL2)
    (hu:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hv:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (W n) (h n) (hh n))) atTop (𝓝 v))
    (T:NNReal):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    ∀X Y:Lp ℝ 2 μ,
    Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 X)→
    Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (W n) (h n) T) atTop (𝓝 Y)→
    inner ℝ (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T+X)
      (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos l T+Y)=
      (T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k+u) (actualPalmRawTagArrowField ρ p l+v)).re:=by
  intro μ X Y hX hY
  have hA: Tendsto (fun n=>actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T+
    actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop
    (𝓝 (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T+X)):=tendsto_const_nhds.add hX
  have hB: Tendsto (fun n=>actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos l T+
    actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (W n) (h n) T) atTop
    (𝓝 (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos l T+Y)):=tendsto_const_nhds.add hY
  have h1:=hA.inner hB (𝕜:=ℝ)
  have h2:= (tendsto_const_nhds (x:=(T:ℝ))).mul (Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=actualPalmRawTagArrowField ρ p k)).add hu |>.inner
      ((tendsto_const_nhds (x:=actualPalmRawTagArrowField ρ p l)).add hv) (𝕜:=ℂ)))
  apply tendsto_nhds_unique h1
  apply h2.congr'
  filter_upwards [] with n
  exact (actualPalmMarkedCorrectedCrossArrowCovariance ρ hρ hρ1 p hp hpos k l (V n) (W n) (g n) (h n) (hg n) (hh n) (hRg n) (hRh n) T).symm

#print axioms actualPalmMarkedCorrectedLimitCrossCovariance
end
end ASEPTwoPin
