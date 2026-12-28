import LuRowlettActualPlanarSobolev
open MeasureTheory Filter Set Real Metric ENNReal
open scoped Topology ENNReal
namespace LuRowlettLogPotential
noncomputable section

def onComplex (g:ℝ×ℝ→ℝ) : ℂ→ℝ := g ∘ Complex.measurableEquivRealProd

theorem planarToComplexIntegral (g:ℝ×ℝ→ℝ) :
    (∫ w:ℂ,onComplex g w) = ∫ p,g p ∂planarMeasure :=
  Complex.volume_preserving_equiv_real_prod.integral_comp Complex.measurableEquivRealProd.measurableEmbedding g

theorem planarToAnnularIntegral (g:ℝ×ℝ→ℝ) (k:ℕ) (hk:k≠0)
    (hz:∀ w∉annulus,onComplex g w=0) :
    (∫ w in annulus,(onComplex g w)^k) = ∫ p,(g p)^k ∂planarMeasure := by
  rw [←planarToComplexIntegral (fun p=>g p^k),←integral_indicator annulusMeasurable]
  congr 1
  funext w
  by_cases hw:w∈annulus
  · rw [Set.indicator_of_mem hw]; rfl
  · rw [Set.indicator_of_notMem hw]
    change 0=onComplex g w^k
    rw [hz w hw,zero_pow hk]

/-- The real-coordinate compactly supported smooth test, now on the actual
complex annulus and without assuming an L4 Sobolev embedding. -/
theorem actualAnnularL4Test (φ dx dy:ℝ×ℝ→ℝ) (hφ:MemLp φ 2 planarMeasure)
    (hx:MemLp dx 2 planarMeasure) (hy:MemLp dy 2 planarMeasure)
    (hdx:∀ x y,HasDerivAt (fun t=>φ (t,y)) (dx (x,y)) x)
    (hdy:∀ x y,HasDerivAt (fun t=>φ (x,t)) (dy (x,y)) y)
    (c:ℝ) (hzeroX:∀ x≤c,∀ y,φ (x,y)=0) (hzeroY:∀ y≤c,∀ x,φ (x,y)=0)
    (hz:∀ w∉annulus,onComplex φ w=0 ∧ onComplex dx w=0 ∧ onComplex dy w=0) :
    MemLp (onComplex φ) 4 annulusMeasure ∧
    Real.sqrt (∫ w in annulus,(onComplex φ w)^4)≤
      (∫ w in annulus,(onComplex φ w)^2)+(∫ w in annulus,(onComplex dx w)^2)+(∫ w in annulus,(onComplex dy w)^2) := by
  obtain ⟨hMem,hb⟩:=planarL4Sobolev φ dx dy hφ hx hy hdx hdy c hzeroX hzeroY
  refine ⟨(hMem.comp_measurePreserving Complex.volume_preserving_equiv_real_prod).mono_measure Measure.restrict_le_self,?_⟩
  rw [planarToAnnularIntegral φ 4 (by norm_num) (fun w hw=>(hz w hw).1),
    planarToAnnularIntegral φ 2 (by norm_num) (fun w hw=>(hz w hw).1),
    planarToAnnularIntegral dx 2 (by norm_num) (fun w hw=>(hz w hw).2.1),
    planarToAnnularIntegral dy 2 (by norm_num) (fun w hw=>(hz w hw).2.2)]
  exact hb

/-- The paper's weighted annular H¹ test estimate for the actual normalized
metric, with the L4 step proved from actual coordinate derivatives. -/
theorem actualMetricWeightedH1Test (μ:SignedMeasure ℂ) (h0:μ.totalVariation {0}=0) (R:ℝ)
    (hμ:∀ᵐ ζ∂μ.totalVariation,‖ζ‖≤R)
    (h f:ℂ→ℝ) (hm:Measurable h) (hc:ContinuousAt h 0)
    (fm:Measurable f) (fc:ContinuousAt f 0) (hf0:f 0=0)
    (γ:ℝ) (hγ:γ≤0) :
    ∀ᶠ r:{r:ℝ // 0<r} in positiveRadiusFilter,∀ (φ dx dy:ℝ×ℝ→ℝ),
      MemLp φ 2 planarMeasure → MemLp dx 2 planarMeasure → MemLp dy 2 planarMeasure →
      (∀ x y,HasDerivAt (fun t=>φ (t,y)) (dx (x,y)) x) →
      (∀ x y,HasDerivAt (fun t=>φ (x,t)) (dy (x,y)) y) →
      ∀ c:ℝ,(∀ x≤c,∀ y,φ (x,y)=0) → (∀ y≤c,∀ x,φ (x,y)=0) →
      (∀ w∉annulus,onComplex φ w=0 ∧ onComplex dx w=0 ∧ onComplex dy w=0) →
      IntegrableOn (fun w=>unsmoothedNormalizedMetric μ h f γ r.val w*(onComplex φ w)^2) annulus volume ∧
      (∫ w in annulus,unsmoothedNormalizedMetric μ h f γ r.val w*(onComplex φ w)^2)≤
        Real.sqrt annularL2Bound*((∫ w in annulus,(onComplex φ w)^2)+(∫ w in annulus,(onComplex dx w)^2)+(∫ w in annulus,(onComplex dy w)^2)) := by
  filter_upwards [actualMetricWeightedTests μ h0 R hμ h f hm hc fm fc hf0 γ hγ] with r hr
  intro φ dx dy hφ hx hy hdx hdy c hzx hzy hz
  obtain ⟨hMem,hS⟩:=actualAnnularL4Test φ dx dy hφ hx hy hdx hdy c hzx hzy hz
  obtain ⟨hi,hb⟩:=hr (onComplex φ) hMem
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg _))⟩

#print axioms actualAnnularL4Test
#print axioms actualMetricWeightedH1Test
end
end LuRowlettLogPotential
