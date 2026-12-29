import ASEPFiniteRangeMarkedCorrectedCrossArrowCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedCorrectedLimitCrossCovariance (D:Finset Site) (hD0:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k l:Fin 2)
    (V W:ℕ→Finset Site) (g h:ℕ→Finset Site→ℂ)
    (hg:∀n B,¬B⊆V n→g n B=0) (hh:∀n B,¬B⊆W n→h n B=0)
    (hRg:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hRh:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (W n) (h n) η).im=0)
    (u v:(ASEPFiniteRangeArrowL2 D))
    (hu:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD0 p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hv:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD0 p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (W n) (h n) (hh n))) atTop (𝓝 v))
    (T:NNReal):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    ∀X Y:Lp ℝ 2 μ,
    Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 X)→
    Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (W n) (h n) T) atTop (𝓝 Y)→
    inner ℝ (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T+X)
      (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos l T+Y)=
      (T:ℝ)*(inner ℂ (asepFiniteRangeRawTagArrowField ρ D p k+u) (asepFiniteRangeRawTagArrowField ρ D p l+v)).re:=by
  intro μ X Y hX hY
  have hA: Tendsto (fun n=>asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T+
    asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop
    (𝓝 (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos k T+X)):=tendsto_const_nhds.add hX
  have hB: Tendsto (fun n=>asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos l T+
    asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (W n) (h n) T) atTop
    (𝓝 (asepFiniteRangeMarkedAxisRawMartingaleL2Vector D ρ hρ hρ1 p hp hpos l T+Y)):=tendsto_const_nhds.add hY
  have h1:=hA.inner hB (𝕜:=ℝ)
  have h2:= (tendsto_const_nhds (x:=(T:ℝ))).mul (Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=asepFiniteRangeRawTagArrowField ρ D p k)).add hu |>.inner
      ((tendsto_const_nhds (x:=asepFiniteRangeRawTagArrowField ρ D p l)).add hv) (𝕜:=ℂ)))
  apply tendsto_nhds_unique h1
  apply h2.congr'
  filter_upwards [] with n
  exact (asepFiniteRangeMarkedCorrectedCrossArrowCovariance D hD0 ρ hρ hρ1 p hp hpos k l (V n) (W n) (g n) (h n) (hg n) (hh n) (hRg n) (hRh n) T).symm

#print axioms asepFiniteRangeMarkedCorrectedLimitCrossCovariance
end
end ASEPTwoPin
