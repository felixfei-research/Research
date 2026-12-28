import LuRowlettActualZeroTraceValueMap
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem lineCompactIntegrationByParts (g h dg dh:ℝ→ℝ)
    (hg:∀ t,HasDerivAt g (dg t) t) (hh:∀ t,HasDerivAt h (dh t) t)
    (hgi:Integrable (fun t=>dg t*h t) volume)
    (hhi:Integrable (fun t=>g t*dh t) volume)
    (hzG:∀ x,2≤|x|→g x=0) (hzH:∀ x,2≤|x|→h x=0) :
    (∫ t,g t*dh t)= -(∫ t,dg t*h t) := by
  have hD:∀ t∈uIcc (-2:ℝ) 2, HasDerivAt (fun x=>g x*h x) (dg t*h t+g t*dh t) t:=
    fun t _=>(hg t).mul (hh t)
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hgi.add hhi).intervalIntegrable
  rw [hzG 2 (by norm_num),hzG (-2) (by norm_num),zero_mul,zero_mul,sub_zero,intervalIntegral.integral_of_le (by norm_num : (-2:ℝ)≤2)] at hFTC
  have he:(fun t=>dg t*h t+g t*dh t)=(Ioc (-2:ℝ) 2).indicator (fun t=>dg t*h t+g t*dh t):=by
    funext t; by_cases ht:t∈Ioc (-2:ℝ) 2
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      have h:2≤|t|:=by
        by_contra! h
        have hh:=abs_lt.mp h
        exact ht ⟨hh.1,hh.2.le⟩
      rw [hzG t h,hzH t h,mul_zero,zero_mul,zero_add]
  have hzero:(∫ t,dg t*h t+g t*dh t)=0:=by
    rw [he,integral_indicator measurableSet_Ioc]; exact hFTC
  rw [integral_add hgi hhi] at hzero
  linarith

theorem testZeroBeyondY (T:AnnularSmoothTest) (x y:ℝ) (hy:2≤|y|) : T.φ (x,y)=0 := by
  let w:=Complex.measurableEquivRealProd.symm (x,y)
  have hnot:w∉annulus:=by
    intro hw
    have h:=Complex.abs_im_le_norm w
    change |y|≤‖w‖ at h
    linarith [hw.2]
  have h:= (T.support w hnot).1
  simpa [onComplex,w] using h

theorem planarTestIntegrationByPartsX (A B:AnnularSmoothTest) :
    (∫ p,A.φ p*B.dx p ∂planarMeasure)= -(∫ p,A.dx p*B.φ p ∂planarMeasure) := by
  have hI₁:Integrable (fun p=>A.φ p*B.dx p) planarMeasure:=A.φL2.integrable_mul B.dxL2
  have hI₂:Integrable (fun p=>A.dx p*B.φ p) planarMeasure:=A.dxL2.integrable_mul B.φL2
  rw [integral_prod_symm _ hI₁,integral_prod_symm _ hI₂,←integral_neg]
  apply integral_congr_ae
  filter_upwards [hI₁.prod_left_ae,hI₂.prod_left_ae] with y h1 h2
  exact lineCompactIntegrationByParts (fun x=>A.φ (x,y)) (fun x=>B.φ (x,y))
    (fun x=>A.dx (x,y)) (fun x=>B.dx (x,y))
    (fun x=>A.derivX x y) (fun x=>B.derivX x y) h2 h1
    (fun x hx=>testZeroBeyondX A x y hx) (fun x hx=>testZeroBeyondX B x y hx)

theorem planarTestIntegrationByPartsY (A B:AnnularSmoothTest) :
    (∫ p,A.φ p*B.dy p ∂planarMeasure)= -(∫ p,A.dy p*B.φ p ∂planarMeasure) := by
  have hI₁:Integrable (fun p=>A.φ p*B.dy p) planarMeasure:=A.φL2.integrable_mul B.dyL2
  have hI₂:Integrable (fun p=>A.dy p*B.φ p) planarMeasure:=A.dyL2.integrable_mul B.φL2
  rw [integral_prod _ hI₁,integral_prod _ hI₂,←integral_neg]
  apply integral_congr_ae
  filter_upwards [hI₁.prod_right_ae,hI₂.prod_right_ae] with x h1 h2
  exact lineCompactIntegrationByParts (fun y=>A.φ (x,y)) (fun y=>B.φ (x,y))
    (fun y=>A.dy (x,y)) (fun y=>B.dy (x,y))
    (fun y=>A.derivY x y) (fun y=>B.derivY x y) h2 h1
    (fun y hy=>testZeroBeyondY A x y hy) (fun y hy=>testZeroBeyondY B x y hy)

theorem planarToAnnularProduct (a b:ℝ×ℝ→ℝ)
    (hz:∀ w∉annulus,onComplex a w=0) :
    (∫ w in annulus,onComplex a w*onComplex b w)=∫ p,a p*b p ∂planarMeasure := by
  rw [←planarToComplexIntegral (fun p=>a p*b p),←integral_indicator annulusMeasurable]
  congr 1
  funext w
  by_cases hw:w∈annulus
  · rw [Set.indicator_of_mem hw]; rfl
  · rw [Set.indicator_of_notMem hw]
    change 0=onComplex a w*onComplex b w
    rw [hz w hw,zero_mul]

theorem annularTestIntegrationByPartsX (A B:AnnularSmoothTest) :
    (∫ w in annulus,onComplex A.φ w*onComplex B.dx w)= -(∫ w in annulus,onComplex A.dx w*onComplex B.φ w) := by
  rw [planarToAnnularProduct A.φ B.dx (fun w hw=>(A.support w hw).1),
    planarToAnnularProduct A.dx B.φ (fun w hw=>(A.support w hw).2.1)]
  exact planarTestIntegrationByPartsX A B

theorem annularTestIntegrationByPartsY (A B:AnnularSmoothTest) :
    (∫ w in annulus,onComplex A.φ w*onComplex B.dy w)= -(∫ w in annulus,onComplex A.dy w*onComplex B.φ w) := by
  rw [planarToAnnularProduct A.φ B.dy (fun w hw=>(A.support w hw).1),
    planarToAnnularProduct A.dy B.φ (fun w hw=>(A.support w hw).2.2)]
  exact planarTestIntegrationByPartsY A B

#print axioms annularTestIntegrationByPartsX
#print axioms annularTestIntegrationByPartsY
end
end LuRowlettLogPotential
