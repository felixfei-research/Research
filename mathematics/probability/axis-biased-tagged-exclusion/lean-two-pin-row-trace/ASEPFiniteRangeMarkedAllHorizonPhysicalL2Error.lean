import ASEPFiniteRangeMarkedPhysicalSubTimeApproximation
import ASEPActualPalmTaggedProxyAllHorizonTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedAllHorizonPhysicalL2Error (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (u:(ASEPFiniteRangeArrowL2 D)) (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (hMass:Tendsto (fun n=>actualPalmMarkedKVMass n*‖actualPalmCylinderLp (V n) (g n) (hg n)‖^2) atTop (𝓝 0))
    (hDef:∀n,‖((actualPalmMarkedKVMass n:ℝ):ℂ) • actualPalmCylinderLp (V n) (g n) (hg n)-
      asepFiniteRangeCylinderGeneratorLp ρ D p (V n) (g n) (hg n)-asepFiniteRangeDriftCloud ρ D p k‖≤
      (1+actualPalmMarkedKVMass n)*(actualPalmMarkedKVMass n)^2)
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (hL:∀t,∃hG:MemLp (M t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _))):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let X:=fun t a=>asepFiniteRangeMarkedAxisRawMartingale D p k t a+M t a
    Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k T a-X T a)^2 ∂μ)) atTop (𝓝 0):=by
  intro μ X
  apply actualPalmAllHorizonSecondMomentTransfer _ (fun T=>integral_nonneg fun _=>sq_nonneg _)
  intro τ hτ
  have H:=asepFiniteRangeMarkedPhysicalSubTimeApproximation D hD ρ hρ hρ1 p hp hpos k V g hg u M hR hMass hDef hU hL τ hτ
  apply H.congr'
  filter_upwards [] with n
  congr 1
  apply integral_congr_ae
  filter_upwards [] with a
  unfold X
  ring
#print axioms asepFiniteRangeMarkedAllHorizonPhysicalL2Error
end
end ASEPTwoPin
