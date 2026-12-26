import LondonActualSiteFockLower
import LondonActualPairIntegralFactor
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 15000000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S ι:Type*} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]

def londonSiteBasisProduct {home:ι→S}(φ:S→Option ι→E→ℝ)(c:LondonSiteOccupation home)(x:S→E):ℝ:=
  ∏s,φ s (c.val s) (x s)

def londonSiteTensorWave {home:ι→S}(φ:S→Option ι→E→ℝ)(F:LondonSiteOccupation home→ℝ)(x:S→E):ℝ:=
  ∑c:LondonSiteOccupation home,F c*londonSiteBasisProduct φ c x

lemma london_site_basis_memLp {home:ι→S}(φ:S→Option ι→E→ℝ)
    (hφ:∀s t,MemLp (φ s t) 2 μ)
    (hOrtho:∀s t u,(∫x:E,φ s t x*φ s u x ∂μ)=if t=u then 1 else 0)
    (c:LondonSiteOccupation home):
    MemLp (londonSiteBasisProduct φ c) 2 (Measure.pi (fun _:S=>μ)):=by
  have H:=actual_london_ground_product_norm μ (fun s=>φ s (c.val s)) (fun s=>hφ s _) (by
    intro s
    have HH:=hOrtho s (c.val s) (c.val s)
    simpa [pow_two] using HH)
  exact H.1

/-- Actual product L² orthonormality, via the genuine coordinate product
measure and not an assumed tensor inner product. -/
theorem actual_london_site_tensor_orthonormal {home:ι→S}(φ:S→Option ι→E→ℝ)
    (hφ:∀s t,MemLp (φ s t) 2 μ)
    (hOrtho:∀s t u,(∫x:E,φ s t x*φ s u x ∂μ)=if t=u then 1 else 0)
    (c d:LondonSiteOccupation home):
    Integrable (fun x:S→E=>londonSiteBasisProduct φ c x*londonSiteBasisProduct φ d x) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,londonSiteBasisProduct φ c x*londonSiteBasisProduct φ d x ∂Measure.pi (fun _:S=>μ))=if c=d then 1 else 0:=by
  have H:=actual_london_integrable_site_product μ (fun s x=>φ s (c.val s) x*φ s (d.val s) x)
    (fun s=>(hφ s _).integrable_mul (hφ s _))
  have he:(fun x:S→E=>londonSiteBasisProduct φ c x*londonSiteBasisProduct φ d x)=
      fun x:S→E=>∏s,φ s (c.val s) (x s)*φ s (d.val s) (x s):=by
    funext x
    unfold londonSiteBasisProduct
    rw [Finset.prod_mul_distrib]
  rw [he]
  refine ⟨H.1,?_⟩
  rw [H.2]
  simp_rw [hOrtho]
  by_cases hc:c=d
  · subst d;simp
  · rw [if_neg hc]
    have Hdiff:∃s:S,c.val s≠d.val s:=by
      by_contra H
      push_neg at H
      exact hc (Subtype.ext (funext H))
    obtain ⟨s,hs⟩:=Hdiff
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp [hs]

/-- Every finite actual physical mode tensor has exactly the coefficient
mass used in the Fock lower estimate. -/
theorem actual_london_site_tensor_mass {home:ι→S}(φ:S→Option ι→E→ℝ)
    (hφ:∀s t,MemLp (φ s t) 2 μ)
    (hOrtho:∀s t u,(∫x:E,φ s t x*φ s u x ∂μ)=if t=u then 1 else 0)
    (F:LondonSiteOccupation home→ℝ):
    MemLp (londonSiteTensorWave φ F) 2 (Measure.pi (fun _:S=>μ)) ∧
      (∫x:S→E,(londonSiteTensorWave φ F x)^2 ∂Measure.pi (fun _:S=>μ))=euclidSq F:=by
  let ν:=Measure.pi (fun _:S=>μ)
  let B:=londonSiteBasisProduct φ (home:=home)
  have hB(c:LondonSiteOccupation home):MemLp (B c) 2 ν:=london_site_basis_memLp μ φ hφ hOrtho c
  have hM:MemLp (londonSiteTensorWave φ F) 2 ν:=memLp_finset_sum _ (fun c _=>(hB c).const_mul _)
  refine ⟨hM,?_⟩
  have hI(c d:LondonSiteOccupation home):Integrable (fun x:S→E=>F c*F d*(B c x*B d x)) ν:=
    ((actual_london_site_tensor_orthonormal μ φ hφ hOrtho c d).1.const_mul _)
  have he:(fun x:S→E=>(londonSiteTensorWave φ F x)^2)=
      fun x:S→E=>∑c,∑d,F c*F d*(B c x*B d x):=by
    funext x
    unfold londonSiteTensorWave
    rw [pow_two,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [he,integral_finset_sum _ (fun c _=>integrable_finset_sum _ (fun d _=>hI c d))]
  unfold euclidSq
  apply Finset.sum_congr rfl
  intro c _
  rw [integral_finset_sum _ (fun d _=>hI c d)]
  have H(d:LondonSiteOccupation home):(∫x:S→E,B c x*B d x ∂ν)=if c=d then 1 else 0:=(actual_london_site_tensor_orthonormal μ φ hφ hOrtho c d).2
  simp_rw [integral_const_mul,H]
  rw [Finset.sum_eq_single c]
  · simp [pow_two]
  · intro d _ hd
    simp [Ne.symm hd]
  · simp

#print axioms actual_london_site_tensor_orthonormal
#print axioms actual_london_site_tensor_mass
end
end LondonLower
