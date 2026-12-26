import LondonActualGroupPartitionMeasure
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {G:Type*} [Fintype G] [DecidableEq G] {I:Type*} [Fintype I]

lemma london_partition_restriction_site_line (g:S→G)(x:S→E)(i:S)(v:E)(t:ℝ):
    londonGroupRestriction g (londonSiteLine x i v t) (g i)=
      londonSiteLine (londonGroupRestriction g x (g i)) (⟨i,rfl⟩:LondonGroupSites g (g i)) v t:=by
  funext j
  by_cases H:j.1=i
  · have hj:j=(⟨i,rfl⟩:LondonGroupSites g (g i)):=Subtype.ext H
    subst j
    simp [londonGroupRestriction,londonSiteLine]
  · have hj:j≠(⟨i,rfl⟩:LondonGroupSites g (g i)):=fun h=>H (congrArg Subtype.val h)
    simp [londonGroupRestriction,londonSiteLine,Function.update_of_ne H,Function.update_of_ne hj]

lemma london_partition_restriction_other_line (g:S→G)(x:S→E)(i:S)(v:E)(t:ℝ)(k:G)(hk:k≠g i):
    londonGroupRestriction g (londonSiteLine x i v t) k=londonGroupRestriction g x k:=by
  funext j
  have hne:j.1≠i:=by intro H;exact hk (by rw [←H,j.2])
  simp [londonGroupRestriction,londonSiteLine,Function.update_of_ne hne]

lemma london_partition_product_line (g:S→G)(W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (x:S→E)(i:S)(v:E)(t:ℝ):
    londonPartitionProduct g W (londonSiteLine x i v t)=
      W (g i) (londonSiteLine (londonGroupRestriction g x (g i)) (⟨i,rfl⟩:LondonGroupSites g (g i)) v t)*
      (∏k∈Finset.univ.erase (g i),W k (londonGroupRestriction g x k)):=by
  unfold londonPartitionProduct
  rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (g i)),london_partition_restriction_site_line]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [london_partition_restriction_other_line _ _ _ _ _ k (Finset.mem_erase.mp hk).1]

lemma london_partition_product_slope (g:S→G)(W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (x:S→E)(i:S)(v:E)
    (hD:DifferentiableAt ℝ (fun t:ℝ=>W (g i) (londonSiteLine (londonGroupRestriction g x (g i)) (⟨i,rfl⟩:LondonGroupSites g (g i)) v t)) 0):
    londonSiteSlope (londonPartitionProduct g W) x i v=
      londonSiteSlope (W (g i)) (londonGroupRestriction g x (g i)) (⟨i,rfl⟩:LondonGroupSites g (g i)) v*
      (∏k∈Finset.univ.erase (g i),W k (londonGroupRestriction g x k)):=by
  unfold londonSiteSlope
  simp_rw [london_partition_product_line]
  rw [deriv_mul_const hD]

/-- Exact single-group replacement in the full physical group
product. Every spectator normalized factor integrates out, no
matter the count/shape or internal size of the other groups. -/
theorem actual_london_partition_one_group_factor (g:S→G)
    (W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hW:∀k,MemLp (W k) 2 (Measure.pi (fun _:LondonGroupSites g k=>μ)))
    (hN:∀k,(∫x:LondonGroupSites g k→E,(W k x)^2 ∂Measure.pi (fun _:LondonGroupSites g k=>μ))=1)
    (q:G)(U:(LondonGroupSites g q→E)→ℝ)(hU:Integrable U (Measure.pi (fun _:LondonGroupSites g q=>μ))):
    Integrable (fun x:S→E=>U (londonGroupRestriction g x q)*(∏k∈Finset.univ.erase q,(W k (londonGroupRestriction g x k))^2))
       (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,U (londonGroupRestriction g x q)*(∏k∈Finset.univ.erase q,(W k (londonGroupRestriction g x k))^2)
       ∂Measure.pi (fun _:S=>μ))=∫x:LondonGroupSites g q→E,U x ∂Measure.pi (fun _:LondonGroupSites g q=>μ):=by
  let A:(k:G)→(LondonGroupSites g k→E)→ℝ:=Function.update (fun k x=>(W k x)^2) q U
  have hA:∀k,Integrable (A k) (Measure.pi (fun _:LondonGroupSites g k=>μ)):=by
    intro k
    by_cases h:k=q
    · subst k;simpa [A] using hU
    · rw [show A k=(fun x=>(W k x)^2) from Function.update_of_ne h _ _]
      exact (hW k).integrable_sq
  have H:=actual_london_group_partition_product_integral μ g A hA
  have he:(fun x:S→E=>∏k:G,A k (londonGroupRestriction g x k))=
      (fun x:S→E=>U (londonGroupRestriction g x q)*(∏k∈Finset.univ.erase q,(W k (londonGroupRestriction g x k))^2)):=by
    funext x
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
    simp only [A,Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [he] at H
  refine ⟨H.1,?_⟩
  rw [H.2,←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  simp only [A,Function.update_self]
  have hOther:(∏k∈Finset.univ.erase q,∫x:LondonGroupSites g k→E,(Function.update (fun k x=>(W k x)^2) q U) k x
    ∂Measure.pi (fun _:LondonGroupSites g k=>μ))=1:=by
    apply Finset.prod_eq_one
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1,hN k]
  rw [hOther,mul_one]

#print axioms actual_london_partition_one_group_factor
end
end LondonLower
