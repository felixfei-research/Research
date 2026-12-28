import LuRowlettActualMetricH1Bound
open MeasureTheory Filter Set Real Metric ENNReal InnerProductSpace
open scoped Topology InnerProductSpace ENNReal
namespace LuRowlettLogPotential
noncomputable section

def pairComplex : ℝ×ℝ→ℂ:=Complex.equivRealProdCLM.symm

theorem onComplex_pairComplex (g:ℝ×ℝ→ℝ) (p:ℝ×ℝ):onComplex g (pairComplex p)=g p:=by
  unfold onComplex pairComplex
  change g (Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm p))=g p
  rw [Complex.equivRealProdCLM.apply_symm_apply]

theorem pairComplex_testSupport (T:AnnularSmoothTest) (p:ℝ×ℝ) (hp:pairComplex p∉annulus):
    T.φ p=0 ∧ T.dx p=0 ∧ T.dy p=0:=by
  simpa only [onComplex_pairComplex] using T.support (pairComplex p) hp

theorem pairComplexDerivX (x y:ℝ):HasDerivAt (fun t=>pairComplex (t,y)) (1:ℂ) x:=by
  simpa [pairComplex,Complex.equivRealProdCLM_symm_apply] using
    (Complex.ofRealCLM.hasFDerivAt (x:=x)).hasDerivAt.add_const ((y:ℂ)*Complex.I)

theorem pairComplexDerivY (x y:ℝ):HasDerivAt (fun t=>pairComplex (x,t)) Complex.I y:=by
  simpa [pairComplex,Complex.equivRealProdCLM_symm_apply] using
    (((Complex.ofRealCLM.hasFDerivAt (x:=y)).hasDerivAt.mul_const Complex.I).const_add (x:ℂ))

theorem actualClassicalTestProductDerivX (F:ℂ→ℝ)
    (hF:∀ w∈closedAnnulus,DifferentiableAt ℝ F w) (T:AnnularSmoothTest) (x y:ℝ):
    HasDerivAt (fun t=>F (pairComplex (t,y))*T.φ (t,y))
      (complexPartial F 1 (pairComplex (x,y))*T.φ (x,y)+F (pairComplex (x,y))*T.dx (x,y)) x := by
  by_cases hp:pairComplex (x,y)∈closedAnnulus
  · exact ((hF _ hp).hasFDerivAt.comp_hasDerivAt x (pairComplexDerivX x y)).mul (T.derivX x y)
  · have hnot:pairComplex (x,y)∉annulus:=fun h=>hp (annulusSubsetClosedAnnulus h)
    obtain ⟨hφ,hx,_⟩:=pairComplex_testSupport T (x,y) hnot
    rw [hφ,hx,mul_zero,mul_zero,add_zero]
    have he:∀ᶠ t in 𝓝 x,pairComplex (t,y)∈closedAnnulusᶜ:=
      (pairComplexDerivX x y).continuousAt.eventually_mem (closedAnnulusCompact.isClosed.isOpen_compl.mem_nhds hp)
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (he.mono fun t ht=>by
      obtain ⟨hz,_,_⟩:=pairComplex_testSupport T (t,y) (fun h=>ht (annulusSubsetClosedAnnulus h))
      simp [hz])

theorem actualClassicalTestProductDerivY (F:ℂ→ℝ)
    (hF:∀ w∈closedAnnulus,DifferentiableAt ℝ F w) (T:AnnularSmoothTest) (x y:ℝ):
    HasDerivAt (fun t=>F (pairComplex (x,t))*T.φ (x,t))
      (complexPartial F Complex.I (pairComplex (x,y))*T.φ (x,y)+F (pairComplex (x,y))*T.dy (x,y)) y := by
  by_cases hp:pairComplex (x,y)∈closedAnnulus
  · exact ((hF _ hp).hasFDerivAt.comp_hasDerivAt y (pairComplexDerivY x y)).mul (T.derivY x y)
  · have hnot:pairComplex (x,y)∉annulus:=fun h=>hp (annulusSubsetClosedAnnulus h)
    obtain ⟨hφ,_,hy⟩:=pairComplex_testSupport T (x,y) hnot
    rw [hφ,hy,mul_zero,mul_zero,add_zero]
    have he:∀ᶠ t in 𝓝 y,pairComplex (x,t)∈closedAnnulusᶜ:=
      (pairComplexDerivY x y).continuousAt.eventually_mem (closedAnnulusCompact.isClosed.isOpen_compl.mem_nhds hp)
    exact (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq (he.mono fun t ht=>by
      obtain ⟨hz,_,_⟩:=pairComplex_testSupport T (x,t) (fun h=>ht (annulusSubsetClosedAnnulus h))
      simp [hz])

theorem actualPlanarClassicalProductIntegrable (F:ℂ→ℝ) (H:ℝ×ℝ→ℝ)
    (hF:MemLp F 2 annulusMeasure) (hH:MemLp H 2 planarMeasure)
    (hHs:∀ w∉annulus,onComplex H w=0):
    Integrable (fun p=>F (pairComplex p)*H p) planarMeasure := by
  have hB:MemLp (onComplex H) 2 annulusMeasure:=onComplexMemLp2 H hH
  let G:=fun w=>F w*onComplex H w
  have hi:IntegrableOn G annulus volume:=hF.integrable_mul hB
  have hG:Integrable G volume:=by
    have he:annulus.indicator G=G:=by
      funext w
      by_cases hw:w∈annulus
      · rw [indicator_of_mem hw]
      · rw [indicator_of_notMem hw,show G w=0 by unfold G;rw [hHs w hw,mul_zero]]
    exact he ▸ hi.integrable_indicator annulusMeasurable
  have hmp:=Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hf:=hmp.integrable_comp_of_integrable hG
  apply hf.congr
  filter_upwards with p
  change G (pairComplex p)=F (pairComplex p)*H p
  unfold G
  rw [onComplex_pairComplex]

theorem actualLineCompactDerivativeIntegralZero (g d:ℝ→ℝ) (hder:∀ x,HasDerivAt g (d x) x)
    (hI:Integrable d volume) (hg0:∀ x,2≤|x|→g x=0) (hd0:∀ x,2≤|x|→d x=0):
    (∫ x,d x)=0 := by
  have he:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hder x) (hI.intervalIntegrable (a:=-2) (b:=2))
  rw [hg0 2 (by norm_num),hg0 (-2) (by norm_num),sub_zero,intervalIntegral.integral_of_le (by norm_num:(-2:ℝ)≤2)] at he
  have hEq:(Ioc (-2:ℝ) 2).indicator d=d:=by
    funext x
    by_cases hx:x∈Ioc (-2:ℝ) 2
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,hd0 x (by
        by_contra! hn
        obtain ⟨h1,h2⟩:=abs_lt.mp hn
        exact hx ⟨h1,h2.le⟩)]
  rw [←integral_indicator measurableSet_Ioc,hEq] at he
  exact he

#print axioms actualClassicalTestProductDerivX
#print axioms actualPlanarClassicalProductIntegrable
#print axioms actualLineCompactDerivativeIntegralZero
end
end LuRowlettLogPotential
