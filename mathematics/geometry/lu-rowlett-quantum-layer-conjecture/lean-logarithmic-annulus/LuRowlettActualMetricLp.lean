import LuRowlettActualSmoothLimit
open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def actualNormalizedError (μ:SignedMeasure ℂ) (h:ℂ→ℝ) (r:ℝ) (w:ℂ) :=
  normalizedSignedPotential μ r w+smoothError h r w

def actualNormalizedMetric (μ:SignedMeasure ℂ) (h:ℂ→ℝ) (γ r:ℝ) (w:ℂ) :=
  ‖w‖^(2*γ)*Real.exp (2*actualNormalizedError μ h r w)

theorem actualErrorLp (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0)
    (h:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0) (p:ℝ) (hp:1≤p) :
    (∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      IntegrableOn (fun w=>expErrorPower p (actualNormalizedError μ h r.val w)) annulus volume) ∧
    Tendsto (fun r:{r:ℝ // 0<r}=>∫ w in annulus,
      expErrorPower p (actualNormalizedError μ h r.val w)) positiveRadiusFilter (𝓝 0) := by
  let V:=fun (r:{r:ℝ // 0<r}) w=>signedKernelPotential (nearSigned r.val r.property μ) w
  let E:=fun (r:{r:ℝ // 0<r}) w=>smoothError h r.val w+signedFarPotential μ r.val w
  let M:=fun (r:{r:ℝ // 0<r})=>smoothUniformBound h r.val+farUniformBound μ r.val
  have hV:∀ r,AEStronglyMeasurable (V r) annulusMeasure:=fun r=>
    (signedKernelPotentialIntegrable (nearSigned r.val r.property μ) (nearSignedSupport r.val r.property μ)).aestronglyMeasurable
  have hE:∀ r,AEStronglyMeasurable (E r) annulusMeasure:=fun r=>smoothPlusFarMeasurable h hm μ r.val
  have hMt:Tendsto M positiveRadiusFilter (𝓝 0):=by
    simpa using (smoothBoundTendsto h hc).add (farUniformBoundTendsto μ)
  obtain ⟨hVi,hVt⟩:=actualNearLpConvergence μ h0 p hp
  obtain ⟨hIi,hIt⟩:=uniformPerturbLp p hp V E M hV hE (smoothFarUniformBound h hc μ) hMt hVi hVt
  have heq:∀ (r:{r:ℝ // 0<r}), (fun w=>expErrorPower p (V r w+E r w))=ᶠ[ae annulusMeasure]
      (fun w=>expErrorPower p (actualNormalizedError μ h r.val w)):=by
    intro r
    filter_upwards [actualSignedPotentialSplitAE μ r.val r.property] with w hw
    unfold actualNormalizedError
    rw [hw]
    dsimp [V,E]; ring_nf
  exact ⟨hIi.mono (fun r hr=>hr.congr (heq r)),hIt.congr' (Eventually.of_forall (fun r=>integral_congr_ae (heq r)))⟩

theorem actualMetricWeightBound (γ:ℝ) (hγ:γ≤0) (p:ℝ) (hp:1≤p)
    (w:ℂ) (hw:w∈annulus) (x:ℝ) :
    |‖w‖^(2*γ)*Real.exp (2*x)-‖w‖^(2*γ)|^p≤expErrorPower p x := by
  have hn:0≤‖w‖^(2*γ):=Real.rpow_nonneg (norm_nonneg _) _
  have h1:‖w‖^(2*γ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hw.1.le (by linarith)
  unfold expErrorPower
  rw [←mul_sub_one,abs_mul,abs_of_nonneg hn]
  exact Real.rpow_le_rpow (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (Real.exp (2*x)-1))]) (by linarith)

theorem actualNormalizedMetricLp (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0)
    (h:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0) (γ:ℝ) (hγ:γ≤0)
    (p:ℝ) (hp:1≤p) :
    (∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      IntegrableOn (fun w=>|actualNormalizedMetric μ h γ r.val w-‖w‖^(2*γ)|^p) annulus volume) ∧
    Tendsto (fun r:{r:ℝ // 0<r}=>∫ w in annulus,
      |actualNormalizedMetric μ h γ r.val w-‖w‖^(2*γ)|^p) positiveRadiusFilter (𝓝 0) := by
  obtain ⟨hI,hT⟩:=actualErrorLp μ h0 h hm hc p hp
  have hB:∀ (r:{r:ℝ // 0<r}),∀ᵐ w∂annulusMeasure,
      |actualNormalizedMetric μ h γ r.val w-‖w‖^(2*γ)|^p≤expErrorPower p (actualNormalizedError μ h r.val w):=by
    intro r
    filter_upwards [ae_restrict_mem annulusMeasurable] with w hw
    exact actualMetricWeightBound γ hγ p hp w hw _
  have hF:∀ (r:{r:ℝ // 0<r}),AEStronglyMeasurable (fun w=>|actualNormalizedMetric μ h γ r.val w-‖w‖^(2*γ)|^p) annulusMeasure:=by
    intro r
    have he:AEStronglyMeasurable (actualNormalizedError μ h r.val) annulusMeasure:=by
      have hV:=(signedKernelPotentialIntegrable (nearSigned r.val r.property μ) (nearSignedSupport r.val r.property μ)).aestronglyMeasurable
      have hE:=smoothPlusFarMeasurable h hm μ r.val
      apply (hV.add hE).congr
      filter_upwards [actualSignedPotentialSplitAE μ r.val r.property] with w hw
      unfold actualNormalizedError
      rw [hw]; simp only [Pi.add_apply]; ring
    have hw:Measurable (fun w:ℂ=>‖w‖^(2*γ)):=by fun_prop
    have hExp:=Real.continuous_exp.comp_aestronglyMeasurable (he.const_mul (2:ℝ))
    have hdiff: AEStronglyMeasurable (fun w=>actualNormalizedMetric μ h γ r.val w-‖w‖^(2*γ)) annulusMeasure:=
      (hw.aestronglyMeasurable.mul hExp).sub hw.aestronglyMeasurable
    exact (Real.continuous_rpow_const (show 0≤p by linarith)).comp_aestronglyMeasurable (continuous_abs.comp_aestronglyMeasurable hdiff)
  have hI2:∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,
      IntegrableOn (fun w=>|actualNormalizedMetric μ h γ r.val w-‖w‖^(2*γ)|^p) annulus volume:=by
    filter_upwards [hI] with r hr
    apply hr.mono' (hF r)
    filter_upwards [hB r] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hw
  refine ⟨hI2,?_⟩
  apply squeeze_zero' _ _ hT
  · exact Eventually.of_forall (fun r=>integral_nonneg (fun w=>Real.rpow_nonneg (abs_nonneg _) _))
  · filter_upwards [hI,hI2] with r hr hr2
    exact integral_mono_ae hr2 hr (hB r)

#print axioms actualErrorLp
#print axioms actualNormalizedMetricLp
end
end LuRowlettLogPotential
