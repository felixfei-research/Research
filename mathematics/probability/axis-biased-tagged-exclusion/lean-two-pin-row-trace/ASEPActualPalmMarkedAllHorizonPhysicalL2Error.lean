import ASEPActualPalmMarkedCorrectedLimitCrossMoment
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedAllHorizonPhysicalL2Error (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (u:ActualPalmArrowL2) (M:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hMass:Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0))
    (hDef:∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
      actualPalmCylinderGeneratorLp ρ p (V n) (g n) (hg n)-actualPalmTaggedDriftCloud ρ p k‖≤
      (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hL:∀t,∃hG:MemLp (M t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _))):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let X:=fun t a=>actualPalmMarkedAxisRawMartingale p k t a+M t a
    Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(actualPalmMarkedCenteredAxisDisplacement ρ p k T a-X T a)^2 ∂μ)) atTop (𝓝 0):=by
  intro μ X
  apply actualPalmAllHorizonSecondMomentTransfer _ (fun T=>integral_nonneg fun _=>sq_nonneg _)
  intro τ hτ
  have H:=actualPalmMarkedPhysicalSubTimeApproximation ρ hρ hρ1 p hp hpos k V g hg u M hR hMass hDef hU hL τ hτ
  apply H.congr'
  filter_upwards [] with n
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  unfold X
  ring
#print axioms actualPalmMarkedAllHorizonPhysicalL2Error
end
end ASEPTwoPin
