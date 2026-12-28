import LuRowlettActualClassicalDataContradiction
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

def actualClassicalSignedPairing (F:ℂ→ℝ) (T:AnnularSmoothTest):ℝ:=
  (∫ w in annulus,complexPartial F 1 w*onComplex T.dx w)+
  (∫ w in annulus,complexPartial F Complex.I w*onComplex T.dy w)

/-- From the actual classical normalized surface coordinates and the actual
signed normal-test functional bound, the entire annular analytic contradiction
follows. The construction of the conformal coordinates and metric from the
surface, the geometric estimate on the normal derivatives, the distributional
identity supplying the signed normal-test bound, and scale escape remain
geometric inputs. No independent L² field, uniform H¹ bound or small
unweighted test functional is assumed. -/
theorem actualClassicalSignedSurfaceContradiction (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (Rμ:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤Rμ)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hlo:-2<γ) (hhi:γ≤ -1)
    (rad:ℕ→{r:ℝ // 0<r}) (hrad:Tendsto rad atTop positiveRadiusFilter)
    (F:{r:ℝ // 0<r}→Fin 3→ℂ→ℝ)
    (hF:∀ r i,ContinuousOn (F r i) closedAnnulus)
    (hFd:∀ r i w,w∈closedAnnulus→DifferentiableAt ℝ (F r i) w)
    (hFc:∀ r i,ContinuousOn (fderiv ℝ (F r i)) closedAnnulus)
    (B:ℝ)
    (hscale:Tendsto (fun r:{r:ℝ // 0<r}=>scaleFactor μ h γ r.val) positiveRadiusFilter atTop)
    (ω:{r:ℝ // 0<r}→ℝ) (hω:Tendsto ω positiveRadiusFilter (𝓝 0)) (hω0:∀ r,0≤ω r)
    (n nx ny:{r:ℝ // 0<r}→Fin 3→ℂ→ℝ)
    (hn:∀ r i,Measurable (n r i)) (hnx:∀ r i,Measurable (nx r i)) (hny:∀ r i,Measurable (ny r i))
    (hn1:∀ r i,∀ᵐ w∂annulusMeasure,|n r i w|≤1)
    (hnD:∀ r i,∀ᵐ w∂annulusMeasure,nx r i w^2+ny r i w^2≤B^2*(scaleFactor μ h γ r.val)^2*unsmoothedNormalizedMetric μ h f γ r.val w)
    (hdual:∀ r i T,|actualClassicalSignedPairing (F r i) T|≤ω r/(scaleFactor μ h γ r.val)*
      Real.sqrt (weightedNormalTestMass (unsmoothedNormalizedMetric μ h f γ r.val) (n r i) (onComplex T.φ) (scaleFactor μ h γ r.val)+
      weightedNormalTestGradient (n r i) (nx r i) (ny r i) (onComplex T.φ) (onComplex T.dx) (onComplex T.dy)))
    (hmetricX:∀ r,∀ᵐ w∂annulusMeasure,‖actualClassicalGradientVector (F r) 1 w‖^2=
      unsmoothedNormalizedMetric μ h f γ r.val w)
    (hmetricY:∀ r,∀ᵐ w∂annulusMeasure,‖actualClassicalGradientVector (F r) Complex.I w‖^2=
      unsmoothedNormalizedMetric μ h f γ r.val w)
    (hmetricXY:∀ r,∀ᵐ w∂annulusMeasure,⟪actualClassicalGradientVector (F r) 1 w,
      actualClassicalGradientVector (F r) Complex.I w⟫_ℝ=0):False := by
  apply actualClassicalDataAnnularContradiction μ h0 Rμ hμ h f hm hc fm fc hf0 γ hlo hhi rad hrad
    (F ∘ rad) (fun k=>hF (rad k)) (fun k=>hFd (rad k)) (fun k=>hFc (rad k)) _ (fun k=>hmetricX (rad k))
    (fun k=>hmetricY (rad k)) (fun k=>hmetricXY (rad k))
  intro i ε hε
  exact hrad.eventually (actualSignedDualTransfer μ h0 Rμ hμ h f hm hc fm fc hf0 γ (by linarith) B hscale ω hω hω0
    (fun r=>actualClassicalSignedPairing (F r i)) (fun r=>n r i) (fun r=>nx r i) (fun r=>ny r i)
    (fun r=>hn r i) (fun r=>hnx r i) (fun r=>hny r i) (fun r=>hn1 r i) (fun r=>hnD r i) (fun r=>hdual r i) ε hε)

#print axioms actualClassicalSignedSurfaceContradiction
end
end LuRowlettLogPotential
