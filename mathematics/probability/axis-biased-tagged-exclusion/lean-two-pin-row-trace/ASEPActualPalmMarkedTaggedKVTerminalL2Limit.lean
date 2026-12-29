import ASEPActualPalmMarkedKVActualCylinderMassDefect
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedTaggedKVTerminalL2Limit (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0):
    ∃(V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0) (u:ActualPalmArrowL2),
      (∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)∧
      Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0)∧
      (∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
       actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)-actualPalmTaggedDriftCloud ρ p k‖≤
      (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)∧
      Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u)∧
      ∀T:NNReal,∃M:Lp ℝ 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 M)∧
      ‖M‖^2=(T:ℝ)*‖u‖^2∧
      inner ℝ (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T) M=(T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k) u).re:=by
  obtain ⟨V,g,hg,hR,hA⟩:=actualPalmTaggedKVRealCylinderSelection ρ hρ hρ1 p hp hpos k
  obtain ⟨u,hu⟩:=actualPalmTaggedKVRealCylinderArrowLimit ρ hρ hρ1 p hp hpos hx hy k hv V g hg hA
  exact ⟨V,g,hg,u,hR,actualPalmTaggedKVRealCylinderMassLimit ρ hρ hρ1 p hp hpos hx hy k hv V g hg hA,
    actualPalmTaggedKVRealCylinderResolventDefect ρ hρ hρ1 p hp hpos k V g hg hA,hu,
    fun T=>actualPalmMarkedCylinderL2ArrowLimitCovariance ρ hρ hρ1 p hp hpos k V g hg hR u hu T⟩

#print axioms actualPalmMarkedTaggedKVTerminalL2Limit
end
end ASEPTwoPin
