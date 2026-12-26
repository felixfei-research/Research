import LondonActualNeutralModeDensity
import LondonActualFiniteSitePairMatrix
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 23000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S ι:Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

def londonSiteFreeMatrixDensity {home:ι→S}(φ:S→Option ι→E→ℝ)(q:S→Option ι→Option ι→E→ℝ)
    (s:S)(c d:LondonSiteOccupation home)(x:S→E):ℝ:=
  q s (c.val s) (d.val s) (x s)*
    ∏k∈Finset.univ.erase s,φ k (c.val k) (x k)*φ k (d.val k) (x k)

def londonSiteFreeTensorDensity {home:ι→S}(φ:S→Option ι→E→ℝ)(q:S→Option ι→Option ι→E→ℝ)
    (F:LondonSiteOccupation home→ℝ)(s:S)(x:S→E):ℝ:=
  ∑c,∑d,F c*F d*londonSiteFreeMatrixDensity φ q s c d x

/-- Actual one-site form matrix element with physical spectators.
Diagonal local eigenforms imply exact diagonal physical tensor form. -/
theorem actual_london_site_free_matrix {home:ι→S}(φ:S→Option ι→E→ℝ)(q:S→Option ι→Option ι→E→ℝ)(a:ι→ℝ)
    (hφ:∀s t,MemLp (φ s t) 2 μ)
    (hOrtho:∀s t u,(∫x:E,φ s t x*φ s u x ∂μ)=if t=u then 1 else 0)
    (hq:∀s t u,Integrable (q s t u) μ)
    (hDiag:∀s t u,(∫x:E,q s t u x ∂μ)=if t=u then t.elim 0 a else 0)
    (s:S)(c d:LondonSiteOccupation home):
    Integrable (londonSiteFreeMatrixDensity φ q s c d) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,londonSiteFreeMatrixDensity φ q s c d x ∂Measure.pi (fun _:S=>μ))=
      if c=d then (c.val s).elim 0 a else 0:=by
  let f:=fun k x=>if k=s then q s (c.val s) (d.val s) x else φ k (c.val k) x*φ k (d.val k) x
  have hf(k:S):Integrable (f k) μ:=by
    by_cases h:k=s
    · simpa [f,h] using hq s (c.val s) (d.val s)
    · simpa [f,h] using (hφ k (c.val k)).integrable_mul (hφ k (d.val k))
  have he:londonSiteFreeMatrixDensity φ q s c d=(fun x:S→E=>∏k,f k (x k)):=by
    funext x
    unfold londonSiteFreeMatrixDensity
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
    have H:f s (x s)=q s (c.val s) (d.val s) (x s):=by simp [f]
    rw [H]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    simp [f,(Finset.mem_erase.mp hk).1]
  have H:=actual_london_integrable_site_product μ f hf
  rw [he]
  refine ⟨H.1,?_⟩
  rw [H.2,←Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  have hQ:(∫x:E,f s x ∂μ)=if c.val s=d.val s then (c.val s).elim 0 a else 0:=by
    simpa [f] using hDiag s (c.val s) (d.val s)
  rw [hQ]
  have hPr:(∏k∈Finset.univ.erase s,∫x:E,f k x ∂μ)=
      ∏k∈Finset.univ.erase s,(if c.val k=d.val k then (1:ℝ) else 0):=by
    apply Finset.prod_congr rfl
    intro k hk
    simpa [f,(Finset.mem_erase.mp hk).1] using hOrtho k (c.val k) (d.val k)
  rw [hPr]
  by_cases hCD:c=d
  · subst d;simp
  · rw [if_neg hCD]
    by_cases hS:c.val s=d.val s
    · obtain ⟨k,hk⟩:∃k:S,c.val k≠d.val k:=by
        by_contra H
        push_neg at H
        exact hCD (Subtype.ext (funext H))
      have hks:k≠s:=fun H=>hk (H.symm ▸ hS)
      have H:(∏k∈Finset.univ.erase s,(if c.val k=d.val k then (1:ℝ) else 0))=0:=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hks,Finset.mem_univ _⟩) (if_neg hk)
      rw [H,mul_zero]
    · simp [hS]

lemma london_site_occupation_energy_sum (home:ι→S)(c:LondonSiteOccupation home)(a:ι→ℝ):
    (∑s:S,(c.val s).elim 0 a)=∑i:ι,if c.val (home i)=some i then a i else 0:=by
  have H(s:S):(c.val s).elim 0 a=∑i:ι,if c.val s=some i then a i else 0:=by
    cases h:c.val s with
    | none=>simp
    | some i=>
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (home i)]
  · intro s _ hs
    exact if_neg (fun H=>hs (c.property s i H).symm)
  · simp

/-- The true integrated one-body finite product form equals precisely
the occupied-mode free energy in the finite physical lower bound. -/
theorem actual_london_site_free_tensor {home:ι→S}(φ:S→Option ι→E→ℝ)(q:S→Option ι→Option ι→E→ℝ)(a:ι→ℝ)
    (hφ:∀s t,MemLp (φ s t) 2 μ)
    (hOrtho:∀s t u,(∫x:E,φ s t x*φ s u x ∂μ)=if t=u then 1 else 0)
    (hq:∀s t u,Integrable (q s t u) μ)
    (hDiag:∀s t u,(∫x:E,q s t u x ∂μ)=if t=u then t.elim 0 a else 0)
    (F:LondonSiteOccupation home→ℝ):
    (∀s:S,Integrable (londonSiteFreeTensorDensity φ q F s) (Measure.pi (fun _:S=>μ))) ∧
      (∑s:S,∫x:S→E,londonSiteFreeTensorDensity φ q F s x ∂Measure.pi (fun _:S=>μ))=
      londonSiteFreeEnergy home F a:=by
  let ν:=Measure.pi (fun _:S=>μ)
  have hI(s:S)(c d:LondonSiteOccupation home):Integrable (fun x:S→E=>F c*F d*londonSiteFreeMatrixDensity φ q s c d x) ν:=
    ((actual_london_site_free_matrix μ φ q a hφ hOrtho hq hDiag s c d).1.const_mul _)
  constructor
  · intro s
    exact integrable_finset_sum _ (fun c _=>integrable_finset_sum _ (fun d _=>hI s c d))
  · have hAt(s:S):(∫x:S→E,londonSiteFreeTensorDensity φ q F s x ∂ν)=
        ∑c:LondonSiteOccupation home,(c.val s).elim 0 a*(F c)^2:=by
      unfold londonSiteFreeTensorDensity
      rw [integral_finset_sum _ (fun c _=>integrable_finset_sum _ (fun d _=>hI s c d))]
      apply Finset.sum_congr rfl
      intro c _
      rw [integral_finset_sum _ (fun d _=>hI s c d)]
      have H(d:LondonSiteOccupation home):(∫x:S→E,londonSiteFreeMatrixDensity φ q s c d x ∂ν)=
        if c=d then (c.val s).elim 0 a else 0:=(actual_london_site_free_matrix μ φ q a hφ hOrtho hq hDiag s c d).2
      simp_rw [integral_const_mul,H]
      rw [Finset.sum_eq_single c]
      · simp;ring
      · intro d _ hd
        simp [Ne.symm hd]
      · simp
    change (∑s:S,∫x:S→E,londonSiteFreeTensorDensity φ q F s x ∂ν)=_
    simp_rw [hAt]
    rw [Finset.sum_comm]
    unfold londonSiteFreeEnergy
    apply Finset.sum_congr rfl
    intro c _
    rw [←Finset.sum_mul,london_site_occupation_energy_sum]

#print axioms actual_london_site_free_matrix
#print axioms actual_london_site_free_tensor
end
end LondonLower
