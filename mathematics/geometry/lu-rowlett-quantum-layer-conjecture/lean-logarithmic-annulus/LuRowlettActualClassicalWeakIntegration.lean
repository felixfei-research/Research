import LuRowlettActualClassicalWeakTest
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem planarClassicalProductIntegral (F:ℂ→ℝ) (H:ℝ×ℝ→ℝ)
    (hHs:∀ w∉annulus,onComplex H w=0):
    (∫ p,F (pairComplex p)*H p ∂planarMeasure)=∫ w in annulus,F w*onComplex H w := by
  let G:=fun p=>F (pairComplex p)
  have he:=planarToAnnularProduct H G hHs
  have hg:∀ w,onComplex G w=F w:=by
    intro w
    unfold onComplex G pairComplex
    change F (Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM w))=F w
    rw [Complex.equivRealProdCLM.symm_apply_apply]
  simpa [G,mul_comm,hg] using he.symm

theorem pairComplexOutsideX (x y:ℝ) (hx:2≤|x|):pairComplex (x,y)∉annulus:=by
  intro hw
  have he:=Complex.abs_re_le_norm (pairComplex (x,y))
  simp [pairComplex,Complex.equivRealProdCLM_symm_apply,Complex.add_re,Complex.mul_re] at he
  have hn:=hw.2
  rw [show pairComplex (x,y)=(x:ℂ)+(y:ℂ)*Complex.I by simp [pairComplex,Complex.equivRealProdCLM_symm_apply]] at hn
  linarith
theorem pairComplexOutsideY (x y:ℝ) (hy:2≤|y|):pairComplex (x,y)∉annulus:=by
  intro hw
  have he:=Complex.abs_im_le_norm (pairComplex (x,y))
  simp [pairComplex,Complex.equivRealProdCLM_symm_apply,Complex.add_im,Complex.mul_im] at he
  have hn:=hw.2
  rw [show pairComplex (x,y)=(x:ℂ)+(y:ℂ)*Complex.I by simp [pairComplex,Complex.equivRealProdCLM_symm_apply]] at hn
  linarith

theorem actualClassicalAnnularTestIBPX (F:ℂ→ℝ)
    (hF:∀ w∈closedAnnulus,DifferentiableAt ℝ F w)
    (hFv:MemLp F 2 annulusMeasure)
    (hFd:MemLp (complexPartial F 1) 2 annulusMeasure)
    (T:AnnularSmoothTest) :
    (∫ w in annulus,F w*onComplex T.dx w)= -(∫ w in annulus,complexPartial F 1 w*onComplex T.φ w) := by
  let A:=fun p=>complexPartial F 1 (pairComplex p)*T.φ p
  let B:=fun p=>F (pairComplex p)*T.dx p
  have hA:Integrable A planarMeasure:=actualPlanarClassicalProductIntegrable _ _ hFd T.φL2 (fun w hw=>(T.support w hw).1)
  have hB:Integrable B planarMeasure:=actualPlanarClassicalProductIntegrable _ _ hFv T.dxL2 (fun w hw=>(T.support w hw).2.1)
  have he: (∫ p,A p+B p ∂planarMeasure)=0:=by
    change (∫ p,(A+B) p ∂(volume.prod volume))=0
    rw [integral_prod_symm _ (hA.add hB)]
    apply integral_eq_zero_of_ae
    filter_upwards [(hA.add hB).prod_left_ae] with y hy
    exact actualLineCompactDerivativeIntegralZero (fun t=>F (pairComplex (t,y))*T.φ (t,y))
      (fun t=>A (t,y)+B (t,y)) (fun x=>actualClassicalTestProductDerivX F hF T x y) hy
      (fun t ht=>by simp [testZeroBeyondX T t y ht])
      (fun t ht=>by
        obtain ⟨hz,hx,_⟩:=pairComplex_testSupport T (t,y) (pairComplexOutsideX t y ht)
        simp [A,B,hz,hx])
  have hs:=integral_add hA hB
  rw [hs] at he
  have h1:=planarClassicalProductIntegral F T.dx (fun w hw=>(T.support w hw).2.1)
  have h2:=planarClassicalProductIntegral (complexPartial F 1) T.φ (fun w hw=>(T.support w hw).1)
  change (∫ p,B p ∂planarMeasure)=_ at h1
  change (∫ p,A p ∂planarMeasure)=_ at h2
  rw [h1,h2] at he
  linarith

theorem actualClassicalAnnularTestIBPY (F:ℂ→ℝ)
    (hF:∀ w∈closedAnnulus,DifferentiableAt ℝ F w)
    (hFv:MemLp F 2 annulusMeasure)
    (hFd:MemLp (complexPartial F Complex.I) 2 annulusMeasure)
    (T:AnnularSmoothTest) :
    (∫ w in annulus,F w*onComplex T.dy w)= -(∫ w in annulus,complexPartial F Complex.I w*onComplex T.φ w) := by
  let A:=fun p=>complexPartial F Complex.I (pairComplex p)*T.φ p
  let B:=fun p=>F (pairComplex p)*T.dy p
  have hA:Integrable A planarMeasure:=actualPlanarClassicalProductIntegrable _ _ hFd T.φL2 (fun w hw=>(T.support w hw).1)
  have hB:Integrable B planarMeasure:=actualPlanarClassicalProductIntegrable _ _ hFv T.dyL2 (fun w hw=>(T.support w hw).2.2)
  have he: (∫ p,A p+B p ∂planarMeasure)=0:=by
    change (∫ p,(A+B) p ∂(volume.prod volume))=0
    rw [integral_prod _ (hA.add hB)]
    apply integral_eq_zero_of_ae
    filter_upwards [(hA.add hB).prod_right_ae] with x hx
    exact actualLineCompactDerivativeIntegralZero (fun t=>F (pairComplex (x,t))*T.φ (x,t))
      (fun t=>A (x,t)+B (x,t)) (fun y=>actualClassicalTestProductDerivY F hF T x y) hx
      (fun t ht=>by simp [testZeroBeyondY T x t ht])
      (fun t ht=>by
        obtain ⟨hz,_,hy⟩:=pairComplex_testSupport T (x,t) (pairComplexOutsideY x t ht)
        simp [A,B,hz,hy])
  have hs:=integral_add hA hB
  rw [hs] at he
  have h1:=planarClassicalProductIntegral F T.dy (fun w hw=>(T.support w hw).2.2)
  have h2:=planarClassicalProductIntegral (complexPartial F Complex.I) T.φ (fun w hw=>(T.support w hw).1)
  change (∫ p,B p ∂planarMeasure)=_ at h1
  change (∫ p,A p ∂planarMeasure)=_ at h2
  rw [h1,h2] at he
  linarith

theorem actualEncodedTestPairing (Y:AnnularScalarL2) (g:ℝ×ℝ→ℝ) (hg:MemLp g 2 planarMeasure):
    ⟪Y,planarScalarLp g hg⟫_ℝ=∫ w in annulus,Y w*onComplex g w := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(onComplexMemLp2 g hg).coeFn_toLp] with w hw
  rw [show (planarScalarLp g hg) w=onComplex g w from hw]
  simp [RCLike.inner_apply,mul_comm]

/-- The actual coordinate weak-gradient identities are proved, for any
classical function differentiable throughout the closed annulus with its
actual L² values and coordinate derivatives. No weak derivative premise is
imposed on the original normalized coordinate field. -/
theorem actualClassicalWeakGradient (F:ℂ→ℝ)
    (hF:∀ w∈closedAnnulus,DifferentiableAt ℝ F w)
    (hFv:MemLp F 2 annulusMeasure)
    (hFdx:MemLp (complexPartial F 1) 2 annulusMeasure)
    (hFdy:MemLp (complexPartial F Complex.I) 2 annulusMeasure)
    (Y:AnnularScalarL2) (V:AnnularGradientL2)
    (hY:(fun w=>Y w)=ᶠ[ae annulusMeasure] F)
    (hVx:(fun w=>V.1 w)=ᶠ[ae annulusMeasure] complexPartial F 1)
    (hVy:(fun w=>V.2 w)=ᶠ[ae annulusMeasure] complexPartial F Complex.I):
    ∀ T:AnnularSmoothTest,⟪Y,T.grad.1⟫_ℝ= -⟪V.1,T.value⟫_ℝ ∧
      ⟪Y,T.grad.2⟫_ℝ= -⟪V.2,T.value⟫_ℝ := by
  intro T
  constructor
  · change ⟪Y,planarScalarLp T.dx T.dxL2⟫_ℝ= -⟪V.1,planarScalarLp T.φ T.φL2⟫_ℝ
    rw [actualEncodedTestPairing,actualEncodedTestPairing]
    have h1 : (fun w=>Y w*onComplex T.dx w)=ᶠ[ae annulusMeasure] (fun w=>F w*onComplex T.dx w):=by
      filter_upwards [hY] with w hw
      rw [hw]
    have h2 : (fun w=>V.1 w*onComplex T.φ w)=ᶠ[ae annulusMeasure] (fun w=>complexPartial F 1 w*onComplex T.φ w):=by
      filter_upwards [hVx] with w hw
      rw [hw]
    rw [integral_congr_ae h1,integral_congr_ae h2]
    exact actualClassicalAnnularTestIBPX F hF hFv hFdx T
  · change ⟪Y,planarScalarLp T.dy T.dyL2⟫_ℝ= -⟪V.2,planarScalarLp T.φ T.φL2⟫_ℝ
    rw [actualEncodedTestPairing,actualEncodedTestPairing]
    have h1 : (fun w=>Y w*onComplex T.dy w)=ᶠ[ae annulusMeasure] (fun w=>F w*onComplex T.dy w):=by
      filter_upwards [hY] with w hw
      rw [hw]
    have h2 : (fun w=>V.2 w*onComplex T.φ w)=ᶠ[ae annulusMeasure] (fun w=>complexPartial F Complex.I w*onComplex T.φ w):=by
      filter_upwards [hVy] with w hw
      rw [hw]
    rw [integral_congr_ae h1,integral_congr_ae h2]
    exact actualClassicalAnnularTestIBPY F hF hFv hFdy T

#print axioms actualClassicalAnnularTestIBPX
#print axioms actualClassicalAnnularTestIBPY
#print axioms actualClassicalWeakGradient
end
end LuRowlettLogPotential
