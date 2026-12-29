import ASEPFiniteRangeMarkedAdaptivePointwiseLimit
import ASEPActualPalmMarkedL2AdaptiveLimitMartingale
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedCompletedEnvMartingaleL2 (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ) (t:NNReal)
    (M:Lp ℝ 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp))
    (hL:Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V (r n)) (g (r n)) t) atTop (𝓝 M))
    (hAE:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      CauchySeq (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a)):
    ∃hG:MemLp (asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      hG.toLp (asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t)=M:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let F:=fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t
  let G:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t
  have hF:∀n,MemLp (F n) 2 μ:=fun n=>asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos _ _ t
  have hP:∀ᵐa∂μ,Tendsto (fun n=>F n a) atTop (𝓝 (G a)):=by
    filter_upwards [hAE] with a ha
    exact actualPalmPointwiseRealLimitTendsto F a ha
  have hEq:=actualPalmL2PointwiseLimitAE μ F hF G M hL hP
  have hG:MemLp G 2 μ:=(Lp.memLp M).ae_eq hEq.symm
  refine ⟨hG,?_⟩
  have hE: (Lp.memLp M).toLp (M:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)=M :=Lp.toLp_coeFn M (Lp.memLp M)
  exact (MemLp.toLp_congr hG (Lp.memLp M) hEq).trans hE

#print axioms asepFiniteRangeMarkedCompletedEnvMartingaleL2
end
end ASEPTwoPin
