import ASEPFiniteRangeMarkedCompletedEnvMartingaleActual
import ASEPActualPalmMarkedCompletedEnvRightContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedCompletedEnvRightContinuousAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ)
    (hA:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,
      ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a-
        asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t a|≤ε):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r v.toNNReal a) (𝓝[≥] t)
        (𝓝 (asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r t.toNNReal a)):=by
  have H:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀n:ℕ,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) v.toNNReal a) (𝓝[≥] t)
        (𝓝 (asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t.toNNReal a)):=by
    rw [ae_all_iff];intro n
    exact asepFiniteRangeMarkedEnvMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos (V (r n)) (g (r n))
  filter_upwards [hA,H] with a ha hc
  exact actualPalmUniformLimitRightContinuous _ _ ha hc

#print axioms asepFiniteRangeMarkedCompletedEnvRightContinuousAE
end
end ASEPTwoPin
