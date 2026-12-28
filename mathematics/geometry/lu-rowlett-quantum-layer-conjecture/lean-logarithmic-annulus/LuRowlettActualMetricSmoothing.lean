import LuRowlettActualConformalMetricLimit
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

/-- The pullback of the unsmoothed metric, where the smooth conformal metric
equals exp(2f) times the original metric and f tends to zero at the puncture. -/
def unsmoothedNormalizedMetric (μ:SignedMeasure ℂ) (h f:ℂ→ℝ) (γ r:ℝ) (w:ℂ) :=
  originalNormalizedMetric μ h γ r w*Real.exp (-2*f ((r:ℂ)*w))

theorem smoothingNormalizationUnchanged (μ:SignedMeasure ℂ) (h f:ℂ→ℝ) (hf0:f 0=0) (r:ℝ) :
    normalizationConstant μ (fun z=>h z-f z) r=normalizationConstant μ h r := by
  simp [normalizationConstant,hf0]

theorem unsmoothedMetricIdentity (μ:SignedMeasure ℂ) (h f:ℂ→ℝ) (hf0:f 0=0) (γ r:ℝ) (w:ℂ) :
    originalNormalizedMetric μ (fun z=>h z-f z) γ r w=unsmoothedNormalizedMetric μ h f γ r w := by
  unfold unsmoothedNormalizedMetric originalNormalizedMetric scaleFactor
  rw [smoothingNormalizationUnchanged μ h f hf0 r]
  have he:conformalLogFactor μ (fun z=>h z-f z) γ ((r:ℂ)*w)=
      conformalLogFactor μ h γ ((r:ℂ)*w)-f ((r:ℂ)*w):=by unfold conformalLogFactor; ring
  rw [he,show 2*(conformalLogFactor μ h γ ((r:ℂ)*w)-f ((r:ℂ)*w))=
    2*conformalLogFactor μ h γ ((r:ℂ)*w)+(-2*f ((r:ℂ)*w)) by ring, Real.exp_add]
  ring

/-- Full annular conformal-factor limit with the smoothing error retained. -/
theorem unsmoothedNormalizedMetricLp (μ:SignedMeasure ℂ)
    (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) (p:ℝ) (hp:1≤p) :
    (∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      IntegrableOn (fun w=>|unsmoothedNormalizedMetric μ h f γ r.val w-‖w‖^(2*γ)|^p) annulus volume) ∧
    Tendsto (fun r:{r:ℝ // 0<r}=>∫ w in annulus,
      |unsmoothedNormalizedMetric μ h f γ r.val w-‖w‖^(2*γ)|^p)
      positiveRadiusFilter (𝓝 0) := by
  simpa only [unsmoothedMetricIdentity μ h f hf0 γ] using
    originalNormalizedMetricLp μ h0 R hμ (fun z=>h z-f z) (hm.sub fm) (hc.sub fc) γ hγ p hp

#print axioms unsmoothedNormalizedMetricLp
end
end LuRowlettLogPotential
