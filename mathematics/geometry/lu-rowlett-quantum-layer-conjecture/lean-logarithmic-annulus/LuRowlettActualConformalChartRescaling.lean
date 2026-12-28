import LuRowlettActualClassicalSignedSurfaceReduction
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

def rescaledCoordinate (X:ℂ→ℝ) (r s:ℝ) (w:ℂ):ℝ:=s⁻¹*X (r • w)

theorem rescaledCoordinateFDeriv (X:ℂ→ℝ) (r s:ℝ) (w:ℂ)
    (hX:DifferentiableAt ℝ X (r • w)):
    fderiv ℝ (rescaledCoordinate X r s) w=(s⁻¹*r) • fderiv ℝ X (r • w) := by
  have hR:HasFDerivAt (fun z:ℂ=>r • z) (r • ContinuousLinearMap.id ℝ ℂ) w := by
    simpa using (hasFDerivAt_id w).const_smul r
  have hc:HasFDerivAt (fun z:ℂ=>X (r • z)) ((fderiv ℝ X (r • w)).comp (r • ContinuousLinearMap.id ℝ ℂ)) w:=
    hX.hasFDerivAt.comp w hR
  have h:=hc.const_smul s⁻¹
  change fderiv ℝ (s⁻¹ • (fun z=>X (r • z))) w=_
  rw [h.fderiv]
  ext z
  simp [smul_smul,mul_assoc]

theorem rescaledCoordinatePartial (X:ℂ→ℝ) (r s:ℝ) (e w:ℂ)
    (hX:DifferentiableAt ℝ X (r • w)):
    complexPartial (rescaledCoordinate X r s) e w=(r/s)*complexPartial X e (r • w) := by
  unfold complexPartial
  rw [rescaledCoordinateFDeriv X r s w hX]
  simp [div_eq_mul_inv,mul_comm,mul_assoc]

theorem rescaledCoordinateGradientVector (X:Fin 3→ℂ→ℝ) (r s:ℝ) (e w:ℂ)
    (hX:∀ i,DifferentiableAt ℝ (X i) (r • w)):
    actualClassicalGradientVector (fun i=>rescaledCoordinate (X i) r s) e w=
      (r/s) • actualClassicalGradientVector X e (r • w) := by
  unfold actualClassicalGradientVector
  apply (WithLp.toLp_injective 2)
  funext i
  change complexPartial (rescaledCoordinate (X i) r s) e w=(r/s)*complexPartial (X i) e (r • w)
  exact rescaledCoordinatePartial _ _ _ _ _ (hX i)

theorem rescaledChartMetric (μ:SignedMeasure ℂ) (h f:ℂ→ℝ) (γ r:ℝ) (hr:0<r)
    (X:Fin 3→ℂ→ℝ) (v:ℂ→ℝ)
    (hX:∀ᵐ w∂annulusMeasure,∀ i,DifferentiableAt ℝ (X i) (r • w))
    (hv:∀ᵐ w∂annulusMeasure,v (r • w)=conformalLogFactor μ h γ ((r:ℂ)*w)-f ((r:ℂ)*w))
    (hx:∀ᵐ w∂annulusMeasure,‖actualClassicalGradientVector X 1 (r • w)‖^2=Real.exp (2*v (r • w)))
    (hy:∀ᵐ w∂annulusMeasure,‖actualClassicalGradientVector X Complex.I (r • w)‖^2=Real.exp (2*v (r • w)))
    (hxy:∀ᵐ w∂annulusMeasure,⟪actualClassicalGradientVector X 1 (r • w),actualClassicalGradientVector X Complex.I (r • w)⟫_ℝ=0):
    let s:=scaleFactor μ h γ r
    let F:=fun i=>rescaledCoordinate (X i) r s
    (∀ᵐ w∂annulusMeasure,‖actualClassicalGradientVector F 1 w‖^2=unsmoothedNormalizedMetric μ h f γ r w) ∧
    (∀ᵐ w∂annulusMeasure,‖actualClassicalGradientVector F Complex.I w‖^2=unsmoothedNormalizedMetric μ h f γ r w) ∧
    (∀ᵐ w∂annulusMeasure,⟪actualClassicalGradientVector F 1 w,actualClassicalGradientVector F Complex.I w⟫_ℝ=0) := by
  dsimp only
  let s:=scaleFactor μ h γ r
  have hs:0<s:=by unfold s scaleFactor; positivity
  have hmetric:∀ᵐ w∂annulusMeasure,unsmoothedNormalizedMetric μ h f γ r w=
       (r/s)^2*Real.exp (2*v (r • w)):=by
    filter_upwards [hv] with w hw
    unfold unsmoothedNormalizedMetric originalNormalizedMetric
    rw [hw,show 2*(conformalLogFactor μ h γ ((r:ℂ)*w)-f ((r:ℂ)*w))=
       2*conformalLogFactor μ h γ ((r:ℂ)*w)+(-2*f ((r:ℂ)*w)) by ring,Real.exp_add]
    change r^2*Real.exp _/s^2*Real.exp _=_
    ring
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hX,hx,hmetric] with w hw hxw hmw
    rw [rescaledCoordinateGradientVector _ _ _ _ _ hw,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hxw]
    exact hmw.symm
  · filter_upwards [hX,hy,hmetric] with w hw hyw hmw
    rw [rescaledCoordinateGradientVector _ _ _ _ _ hw,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hyw]
    exact hmw.symm
  · filter_upwards [hX,hxy] with w hw hxyw
    rw [rescaledCoordinateGradientVector _ _ _ _ _ hw,rescaledCoordinateGradientVector _ _ _ _ _ hw,real_inner_smul_left,real_inner_smul_right,hxyw,mul_zero,mul_zero]

#print axioms rescaledCoordinateFDeriv
#print axioms rescaledChartMetric
end
end LuRowlettLogPotential
