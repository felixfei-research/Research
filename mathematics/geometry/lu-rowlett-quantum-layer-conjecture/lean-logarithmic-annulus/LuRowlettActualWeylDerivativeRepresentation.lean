import LuRowlettActualWeakConvolutionPairing
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal Convolution
namespace LuRowlettLogPotential
noncomputable section

theorem actualWeylDerivativeRepresentation (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hweak:∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ)
    (horth:∀ T:AnnularSmoothTest,⟪V,T.grad⟫_ℝ=0)
    (W:ℂ→ℝ) (hWs:ContinuousOn W annulus) (hWe:W=ᶠ[ae annulusMeasure] (fun w=>Y w))
    (z:ℂ) (R:ℝ) (hR:0<R) (hA:closedBall z (7*R)⊆annulus) (e:ℂ) :
    complexPartial W e z=(∫ w,radialMollifier R hR w)⁻¹*
      actualMollification (annulus.indicator (fun w=>Y w)) (complexPartial (radialMollifier R hR) e) z := by
  let F:=annulus.indicator (fun w=>Y w)
  let g:=radialMollifier R hR
  let m:ℝ:=∫ w,g w
  let G:=fun x=>m⁻¹*actualMollification F g x
  have hEq:EqOn W G (ball z R):=by
    intro x hx
    apply actualWeylRadialRepresentation Y V hweak horth W hWs hWe x R hR
    intro w hw
    apply hA
    rw [mem_closedBall]
    exact (dist_triangle w x z).trans (by linarith [mem_ball.mp hx,mem_closedBall.mp hw])
  have he:W=ᶠ[𝓝 z] G:=mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hR)) hEq
  have hD:complexPartial W e z=complexPartial G e z:=
    congrArg (fun L:ℂ→L[ℝ]ℝ=>L e) he.fderiv_eq
  rw [hD]
  have hF:LocallyIntegrable F volume:=(actualZeroExtensionIntegrable Y).locallyIntegrable
  have hg:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) g:=radialMollifierSmooth R hR
  have hgc:HasCompactSupport g:=radialMollifierCompact R hR
  have hc:ContDiff ℝ (↑(⊤:ℕ∞):WithTop ℕ∞) (actualMollification F g):=
    hgc.contDiff_convolution_right _ hF hg
  have hm:complexPartial G e z=m⁻¹*complexPartial (actualMollification F g) e z:=by
    unfold G complexPartial
    rw [show (fun x=>m⁻¹*actualMollification F g x)=m⁻¹ • actualMollification F g from rfl,
      fderiv_const_smul ((hc.differentiable (by simp)).differentiableAt)]
    rfl
  rw [hm,actualMollificationPartial F g hF hg hgc]

#print axioms actualWeylDerivativeRepresentation
end
end LuRowlettLogPotential
