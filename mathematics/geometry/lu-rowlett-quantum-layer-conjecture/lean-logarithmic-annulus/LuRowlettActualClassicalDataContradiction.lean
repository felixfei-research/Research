import LuRowlettActualClassicalDataEncoding
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

/-- Fully composed actual analytic contradiction directly from the classical
normalized coordinate functions. The mean-zero L² values, weak-gradient
identity, uniform H¹ bound and all extraction are constructed, not assumed.
Only the original geometric production of the conformal metric data and
vanishing signed-dual pairing is external. -/
theorem actualClassicalDataAnnularContradiction (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (Rμ:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤Rμ)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hlo:-2<γ) (hhi:γ≤ -1)
    (rad:ℕ→{r:ℝ // 0<r}) (hrad:Tendsto rad atTop positiveRadiusFilter)
    (F:ℕ→Fin 3→ℂ→ℝ)
    (hF:∀ n i,ContinuousOn (F n i) closedAnnulus)
    (hFd:∀ n i w,w∈closedAnnulus→DifferentiableAt ℝ (F n i) w)
    (hFc:∀ n i,ContinuousOn (fderiv ℝ (F n i)) closedAnnulus)
    (hsmall:∀ i ε,0<ε→∀ᶠ n in atTop,∀ T:AnnularSmoothTest,
      |(∫ w in annulus,complexPartial (F n i) 1 w*onComplex T.dx w)+
       (∫ w in annulus,complexPartial (F n i) Complex.I w*onComplex T.dy w)|≤ε*Real.sqrt T.energy)
    (hmetricX:∀ n,∀ᵐ w∂annulusMeasure,‖actualClassicalGradientVector (F n) 1 w‖^2=
      unsmoothedNormalizedMetric μ h f γ (rad n).val w)
    (hmetricY:∀ n,∀ᵐ w∂annulusMeasure,‖actualClassicalGradientVector (F n) Complex.I w‖^2=
      unsmoothedNormalizedMetric μ h f γ (rad n).val w)
    (hmetricXY:∀ n,∀ᵐ w∂annulusMeasure,⟪actualClassicalGradientVector (F n) 1 w,
      actualClassicalGradientVector (F n) Complex.I w⟫_ℝ=0):False := by
  let Y:=fun n i=>actualClassicalCentered (F n i) (hF n i)
  let V:=fun n i=>actualClassicalGradient (F n i) (hFc n i)
  apply actualClassicalAnnularAnalyticContradiction μ h0 Rμ hμ h f hm hc fm fc hf0 γ hlo hhi rad hrad F hF hFd hFc Y V
  · intro n i
    exact MemLp.coeFn_toLp (continuousAnnularMemLp _ ((hF n i).sub (continuousOn_const (c:=annularMean (F n i)))))
  · intro n i
    exact MemLp.coeFn_toLp (continuousAnnularMemLp _ ((hFc n i).clm_apply (continuousOn_const (c:=(1:ℂ)))))
  · intro n i
    exact MemLp.coeFn_toLp (continuousAnnularMemLp _ ((hFc n i).clm_apply (continuousOn_const (c:=Complex.I))))
  · intro i ε hε
    filter_upwards [hsmall i ε hε] with n hn
    intro T
    change |⟪actualClassicalGradient (F n i) (hFc n i),T.grad⟫_ℝ|≤_
    rw [actualClassicalGradientPairing]
    exact hn T
  · intro n
    filter_upwards [(actualClassicalGradientAE (F n) (hFc n)).1,hmetricX n] with w hw hx
    change ‖actualGradientVectorX (fun i=>actualClassicalGradient (F n i) (hFc n i)) w‖^2=_
    rw [hw]
    exact hx
  · intro n
    filter_upwards [(actualClassicalGradientAE (F n) (hFc n)).2,hmetricY n] with w hw hy
    change ‖actualGradientVectorY (fun i=>actualClassicalGradient (F n i) (hFc n i)) w‖^2=_
    rw [hw]
    exact hy
  · intro n
    filter_upwards [(actualClassicalGradientAE (F n) (hFc n)).1,(actualClassicalGradientAE (F n) (hFc n)).2,hmetricXY n] with w hx hy hxy
    change ⟪actualGradientVectorX (fun i=>actualClassicalGradient (F n i) (hFc n i)) w,
      actualGradientVectorY (fun i=>actualClassicalGradient (F n i) (hFc n i)) w⟫_ℝ=0
    rw [hx,hy]
    exact hxy

#print axioms actualClassicalDataAnnularContradiction
end
end LuRowlettLogPotential
