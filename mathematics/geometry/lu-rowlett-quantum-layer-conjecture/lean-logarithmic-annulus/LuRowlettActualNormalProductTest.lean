import LuRowlettActualGaussWeingartenBound
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

theorem annularContinuousMultiplierL2 (F:ℂ→ℝ) (hF:ContinuousOn F closedAnnulus)
    (H:ℝ×ℝ→ℝ) (hH:MemLp H 2 planarMeasure)
    (hs:∀ w∉annulus,onComplex H w=0):
    MemLp (fun p=>F (pairComplex p)*H p) 2 planarMeasure := by
  obtain ⟨C,hC⟩:∃ C:ℝ,∀ w∈closedAnnulus,‖F w‖≤C:=by
    have hb: BddAbove ((fun w=>‖F w‖) '' closedAnnulus):=(closedAnnulusCompact.image_of_continuousOn hF.norm).bddAbove
    obtain ⟨C,hC⟩:=hb
    exact ⟨C,fun w hw=>hC ⟨w,hw,rfl⟩⟩
  let G:=fun w=>F w*onComplex H w
  have hHM:=onComplexMemLp2 H hH
  have hG:MemLp G 2 annulusMeasure:=by
    apply (hHM.norm.const_mul C).mono'
    · exact ((hF.mono annulusSubsetClosedAnnulus).aestronglyMeasurable annulusMeasurable).mul hHM.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem annulusMeasurable] with w hw
      unfold G
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC w (annulusSubsetClosedAnnulus hw)) (norm_nonneg _)
  have hGv:MemLp G 2 volume:=by
    have he:annulus.indicator G=G:=by
      funext w
      by_cases hw:w∈annulus
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw,show G w=0 by unfold G;rw [hs w hw,mul_zero]]
    exact he ▸ (memLp_indicator_iff_restrict annulusMeasurable).2 hG
  have hp:=hGv.comp_measurePreserving (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)
  apply hp.ae_eq
  filter_upwards with p
  change G (pairComplex p)=_
  unfold G
  rw [onComplex_pairComplex]

/-- The normal-multiplied test is an actual separately differentiable test
with zero extension and actual L² value and derivative functions. -/
def actualNormalProductTest (N:ℂ→ℝ)
    (hN:ContinuousOn N closedAnnulus)
    (hNd:∀ w∈closedAnnulus,DifferentiableAt ℝ N w)
    (hNc:ContinuousOn (fderiv ℝ N) closedAnnulus)
    (T:AnnularSmoothTest):AnnularSmoothTest where
  φ:=fun p=>N (pairComplex p)*T.φ p
  dx:=fun p=>complexPartial N 1 (pairComplex p)*T.φ p+N (pairComplex p)*T.dx p
  dy:=fun p=>complexPartial N Complex.I (pairComplex p)*T.φ p+N (pairComplex p)*T.dy p
  φL2:=annularContinuousMultiplierL2 N hN T.φ T.φL2 (fun w hw=>(T.support w hw).1)
  dxL2:=(annularContinuousMultiplierL2 _ (hNc.clm_apply continuousOn_const) T.φ T.φL2 (fun w hw=>(T.support w hw).1)).add
    (annularContinuousMultiplierL2 N hN T.dx T.dxL2 (fun w hw=>(T.support w hw).2.1))
  dyL2:=(annularContinuousMultiplierL2 _ (hNc.clm_apply continuousOn_const) T.φ T.φL2 (fun w hw=>(T.support w hw).1)).add
    (annularContinuousMultiplierL2 N hN T.dy T.dyL2 (fun w hw=>(T.support w hw).2.2))
  derivX:=actualClassicalTestProductDerivX N hNd T
  derivY:=actualClassicalTestProductDerivY N hNd T
  cutoff:=T.cutoff
  zeroX:=by intro x hx y;rw [T.zeroX x hx y,mul_zero]
  zeroY:=by intro y hy x;rw [T.zeroY y hy x,mul_zero]
  support:=by
    intro w hw
    obtain ⟨hφ,hx,hy⟩:=T.support w hw
    change T.φ (w.re,w.im)=0 at hφ
    change T.dx (w.re,w.im)=0 at hx
    change T.dy (w.re,w.im)=0 at hy
    unfold onComplex
    simp [hφ,hx,hy]

theorem normalProductTestComponents (N:ℂ→ℝ) (hN:ContinuousOn N closedAnnulus)
    (hNd:∀ w∈closedAnnulus,DifferentiableAt ℝ N w)
    (hNc:ContinuousOn (fderiv ℝ N) closedAnnulus)
    (T:AnnularSmoothTest) (w:ℂ):
    let S:=actualNormalProductTest N hN hNd hNc T
    onComplex S.φ w=N w*onComplex T.φ w ∧
    onComplex S.dx w=complexPartial N 1 w*onComplex T.φ w+N w*onComplex T.dx w ∧
    onComplex S.dy w=complexPartial N Complex.I w*onComplex T.φ w+N w*onComplex T.dy w := by
  have hp:pairComplex (w.re,w.im)=w:=by
    change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM w)=w
    exact Complex.equivRealProdCLM.symm_apply_apply _
  unfold actualNormalProductTest onComplex
  change _∧_∧_
  simp [hp]

#print axioms annularContinuousMultiplierL2
#print axioms normalProductTestComponents
end
end LuRowlettLogPotential
