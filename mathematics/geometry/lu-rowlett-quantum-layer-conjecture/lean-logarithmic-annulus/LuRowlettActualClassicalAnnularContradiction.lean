import LuRowlettActualClassicalWeakIntegration
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section


theorem actualCenteredClassicalWeakGradient (F:ℂ→ℝ)
    (hF:ContinuousOn F closedAnnulus)
    (hFd:∀ w∈closedAnnulus,DifferentiableAt ℝ F w)
    (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hY:(fun w=>Y w)=ᶠ[ae annulusMeasure] (fun w=>F w-annularMean F))
    (hVx:(fun w=>V.1 w)=ᶠ[ae annulusMeasure] complexPartial F 1)
    (hVy:(fun w=>V.2 w)=ᶠ[ae annulusMeasure] complexPartial F Complex.I):
    ∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ := by
  let G:=fun w=>F w-annularMean F
  have hGd:∀ w∈closedAnnulus,DifferentiableAt ℝ G w:=fun w hw=>(hFd w hw).sub (differentiableAt_const (annularMean F))
  have hGv:MemLp G 2 annulusMeasure:=continuousAnnularMemLp _ (hF.sub continuousOn_const)
  have he:∀ e, (complexPartial F e)=ᶠ[ae annulusMeasure] complexPartial G e:=by
    intro e
    filter_upwards [ae_restrict_mem annulusMeasurable] with w hw
    unfold complexPartial G
    change (fderiv ℝ F w) e=(fderiv ℝ (F-(fun _ : ℂ=>annularMean F)) w) e
    rw [fderiv_sub (hFd w (annulusSubsetClosedAnnulus hw)) (differentiableAt_const (annularMean F))]
    have hc:fderiv ℝ (fun _ : ℂ=>annularMean F) w=0:=(hasFDerivAt_const (annularMean F) w).fderiv
    rw [hc]
    simp
  have hdx:=hVx.trans (he 1)
  have hdy:=hVy.trans (he Complex.I)
  exact actualClassicalWeakGradient G hGd hGv ((Lp.memLp V.1).ae_eq hdx) ((Lp.memLp V.2).ae_eq hdy) Y V hY hdx hdy

theorem actualClassicalAnnularAnalyticContradiction (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (Rμ:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤Rμ)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hlo:-2<γ) (hhi:γ≤ -1)
    (rad:ℕ→{r:ℝ // 0<r}) (hrad:Tendsto rad atTop positiveRadiusFilter)
    (F:ℕ→Fin 3→ℂ→ℝ)
    (hF:∀ n i,ContinuousOn (F n i) closedAnnulus)
    (hFd:∀ n i w,w∈closedAnnulus→DifferentiableAt ℝ (F n i) w)
    (hFc:∀ n i,ContinuousOn (fderiv ℝ (F n i)) closedAnnulus)
    (Y:ℕ→Fin 3→AnnularScalarL2) (V:ℕ→Fin 3→AnnularGradientL2)
    (hY:∀ n i,(fun w=>Y n i w)=ᶠ[ae annulusMeasure] (fun w=>F n i w-annularMean (F n i)))
    (hVx:∀ n i,(fun w=>(V n i).1 w)=ᶠ[ae annulusMeasure] complexPartial (F n i) 1)
    (hVy:∀ n i,(fun w=>(V n i).2 w)=ᶠ[ae annulusMeasure] complexPartial (F n i) Complex.I)
    (hsmall:∀ i ε,0<ε→∀ᶠ n in atTop,∀ T:AnnularSmoothTest,|⟪V n i,T.grad⟫_ℝ|≤ε*Real.sqrt T.energy)
    (hmetricX:∀ n,∀ᵐ w∂annulusMeasure,‖actualGradientVectorX (V n) w‖^2=
      unsmoothedNormalizedMetric μ h f γ (rad n).val w)
    (hmetricY:∀ n,∀ᵐ w∂annulusMeasure,‖actualGradientVectorY (V n) w‖^2=
      unsmoothedNormalizedMetric μ h f γ (rad n).val w)
    (hmetricXY:∀ n,∀ᵐ w∂annulusMeasure,⟪actualGradientVectorX (V n) w,actualGradientVectorY (V n) w⟫_ℝ=0):False := by
  obtain ⟨M,hM⟩:=actualMeanCenteredMetricH1Uniform μ h0 Rμ hμ h f hm hc fm fc hf0 γ (by linarith) rad hrad F hF hFd hFc Y V hY hVx hVy hmetricX hmetricY
  exact actualAnnularAnalyticContradiction μ h0 Rμ hμ h f hm hc fm fc hf0 γ hlo hhi rad hrad Y V M hM
    (fun n i=>actualCenteredClassicalWeakGradient (F n i) (hF n i) (hFd n i) (Y n i) (V n i) (hY n i) (hVx n i) (hVy n i))
    hsmall hmetricX hmetricY hmetricXY

#print axioms actualCenteredClassicalWeakGradient
#print axioms actualClassicalAnnularAnalyticContradiction
end
end LuRowlettLogPotential
