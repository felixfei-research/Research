import ASEPFiniteRangeMarkedPhysicalRemainderEnergyBound
import ASEPActualPalmMarkedPhysicalMartingaleLimitDistance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedPhysicalMartingaleLimitDistance (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (T:NNReal) (M:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hM:MemLp M 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp))
    (hL:Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T) atTop (𝓝 (hM.toLp M))) (n:ℕ):
    (∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p (V n) (g n) T a-M a)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      (T:ℝ)*‖asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))-u‖^2:=by
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  let q:=fun m=>asepFiniteRangeMarkedCylinderGraphVector D ρ p (V m) (g m) (hg m)
  let X:=fun m=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V m) (g m) T
  have he (m:ℕ):‖X n-X m‖^2=(T:ℝ)*‖G (q n)-G (q m)‖^2:=by
    have H:=asepFiniteRangeMarkedCylinderMartingaleL2Distance D hD ρ hρ hρ1 p hp hpos (V n) (V m) (g n) (g m) (hg n) (hg m) (hR n) (hR m) T
    change ‖X n-X m‖^2=2*(T:ℝ)*actualPalmGraphEnergy ((q n-q m).1) at H
    have H2:=asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos (q n-q m).1 (q n-q m).2
    change ‖G (q n-q m)‖^2=_ at H2
    rw [map_sub] at H2
    rw [H,H2]
    ring
  have H1:Tendsto (fun m=>‖X n-X m‖^2) atTop (𝓝 (‖X n-hM.toLp M‖^2)):= (tendsto_const_nhds.sub hL).norm.pow 2
  have H2:Tendsto (fun m=>(T:ℝ)*‖G (q n)-G (q m)‖^2) atTop (𝓝 ((T:ℝ)*‖G (q n)-u‖^2)):=tendsto_const_nhds.mul ((tendsto_const_nhds.sub hU).norm.pow 2)
  have H3:=tendsto_nhds_unique H1 (H2.congr' (Eventually.of_forall fun m=>(he m).symm))
  change ‖asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) T-hM.toLp M‖^2=_ at H3
  unfold asepFiniteRangeMarkedCylinderMartingaleL2Vector at H3
  rw [←MemLp.toLp_sub,actualPalmRealLpSquareIntegral] at H3
  exact H3

#print axioms asepFiniteRangeMarkedPhysicalMartingaleLimitDistance
end
end ASEPTwoPin
