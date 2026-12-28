import LuRowlettActualNormalization
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

/-- The normalized metric in the paper's original variables, with its explicit
normalization constant and scaling factor. -/
def originalNormalizedMetric (μ:SignedMeasure ℂ) (h:ℂ→ℝ) (γ r:ℝ) (w:ℂ) :=
  r^2*Real.exp (2*conformalLogFactor μ h γ ((r:ℂ)*w))/(scaleFactor μ h γ r)^2

/-- Actual signed logarithmic potential end convergence. No abstract kernel
bound, Jensen, stationarity or limiting-metric hypothesis is a premise. -/
theorem originalNormalizedMetricLp (μ:SignedMeasure ℂ)
    (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (γ:ℝ) (hγ:γ≤0) (p:ℝ) (hp:1≤p) :
    (∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      IntegrableOn (fun w=>|originalNormalizedMetric μ h γ r.val w-‖w‖^(2*γ)|^p) annulus volume) ∧
    Tendsto (fun r:{r:ℝ // 0<r}=>∫ w in annulus,
      |originalNormalizedMetric μ h γ r.val w-‖w‖^(2*γ)|^p)
      positiveRadiusFilter (𝓝 0) := by
  obtain ⟨hi,ht⟩:=actualNormalizedMetricLp μ h0 h hm hc γ hγ p hp
  have he:∀ r:{r:ℝ // 0<r},
      (fun w=>|actualNormalizedMetric μ h γ r.val w-‖w‖^(2*γ)|^p) =ᶠ[ae annulusMeasure]
      (fun w=>|originalNormalizedMetric μ h γ r.val w-‖w‖^(2*γ)|^p):=by
    intro r
    filter_upwards [actualOriginalMetricAE μ R hμ h γ r.val r.property] with w hw
    rw [hw]; rfl
  exact ⟨hi.mono (fun r hr=>hr.congr (he r)),ht.congr' (Eventually.of_forall (fun r=>integral_congr_ae (he r)))⟩

#print originalNormalizedMetricLp
#print axioms originalNormalizedMetricLp
end
end LuRowlettLogPotential
