import ASEPActualPalmMarkedRawAxisArrowCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmMarkedCorrectedTerminalVariance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (T:NNReal) (u:ActualPalmArrowL2)
    (M:Lp ℝ 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp))
    (hM:‖M‖^2=(T:ℝ)*‖u‖^2)
    (hCross:inner ℝ (actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T) M=
      (T:ℝ)*(inner ℂ (actualPalmRawTagArrowField ρ p k) u).re):
    ‖actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T+M‖^2=
      (T:ℝ)*‖actualPalmRawTagArrowField ρ p k+u‖^2:=by
  let R:=actualPalmMarkedAxisRawMartingaleL2Vector ρ hρ hρ1 p hp hpos k T
  let a:=actualPalmRawTagArrowField ρ p k
  have hR:=actualPalmMarkedRawAxisL2ArrowCovariance ρ hρ hρ1 p hp hpos k k T
  change inner ℝ R R=(T:ℝ)*(inner ℂ a a).re at hR
  have he:(inner ℂ a a).re=‖a‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) a
  rw [real_inner_self_eq_norm_sq,he] at hR
  change ‖R+M‖^2=(T:ℝ)*‖a+u‖^2
  rw [norm_add_sq_real,norm_add_sq (𝕜:=ℂ)]
  change _=(T:ℝ)*(‖a‖^2+2*(inner ℂ a u).re+‖u‖^2)
  rw [hR,hM,hCross]
  ring

#print axioms actualPalmMarkedCorrectedTerminalVariance
end
end ASEPTwoPin
