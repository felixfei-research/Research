import LondonActualOneGroupFermionUpper
import Mathlib.MeasureTheory.Integral.Pi
namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 6500000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]
variable {S:Type*} [Fintype S] [DecidableEq S] {G:Type*} [Fintype G] [DecidableEq G]

abbrev LondonGroupSites (g:S→G)(k:G):={i:S//g i=k}
def londonGroupRestriction (g:S→G)(x:S→E)(k:G):LondonGroupSites g k→E:=fun i=>x i.1

def londonPartitionEquiv (g:S→G):(S→E)≃ᵐ((k:G)→LondonGroupSites g k→E):=
    (MeasurableEquiv.piCongrLeft (fun _:S=>E) (Equiv.sigmaFiberEquiv g)).symm.trans
    (MeasurableEquiv.piCurry (fun (k:G) (_:LondonGroupSites g k)=>E))

lemma london_partition_equiv_apply (g:S→G)(x:S→E):
    londonPartitionEquiv g x=londonGroupRestriction g x:=rfl

/-- Exact measure equivalence of product Haar on all atoms and
nested disjoint group product. Proven on every site-measurable
rectangle using uniqueness of product measures, not an artificial
factorization of correlated trial densities. -/
theorem actual_london_group_partition_measure (g:S→G):
    MeasurePreserving (londonPartitionEquiv (E:=E) g)
      (Measure.pi (fun _:S=>μ))
      (Measure.pi (fun k:G=>Measure.pi (fun _:LondonGroupSites g k=>μ))):=by
  let D:=fun k:G=>LondonGroupSites g k
  let e:=MeasurableEquiv.piCurry (fun (k:G) (_:D k)=>E)
  let ν:=Measure.pi (fun _:Σ k:G,D k=>μ)
  let γ:=Measure.pi (fun k:G=>Measure.pi (fun _:D k=>μ))
  have hB:MeasurePreserving e.symm γ ν:=by
    refine ⟨e.symm.measurable,?_⟩
    symm
    apply Measure.pi_eq
    intro t ht
    rw [MeasurableEquiv.map_apply]
    have he:(e.symm ⁻¹' (univ.pi t))=univ.pi (fun k:G=>univ.pi (fun i:D k=>t ⟨k,i⟩)):=by
      ext x
      simp [e,MeasurableEquiv.coe_piCurry_symm,Sigma.uncurry]
      exact ⟨fun h k i=>h ⟨k,i⟩,fun h p=>h p.1 p.2⟩
    rw [he]
    unfold γ
    rw [Measure.pi_pi]
    simp_rw [Measure.pi_pi,Fintype.prod_sigma]
  have hC:MeasurePreserving e ν γ:=by
    simpa using hB.symm e.symm
  have hA:MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _:S=>E) (Equiv.sigmaFiberEquiv g))
    ν (Measure.pi (fun _:S=>μ)):=measurePreserving_piCongrLeft (fun _:S=>μ) (Equiv.sigmaFiberEquiv g)
  exact hC.comp (hA.symm _)

/-- Full physical integral factored across arbitrary disjoint
group restrictions, including variable cardinalities. -/
theorem actual_london_group_partition_product_integral (g:S→G)
    (F:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hI:∀k,Integrable (F k) (Measure.pi (fun _:LondonGroupSites g k=>μ))):
    Integrable (fun x:S→E=>∏k:G,F k (londonGroupRestriction g x k)) (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,∏k:G,F k (londonGroupRestriction g x k) ∂Measure.pi (fun _:S=>μ))=
      ∏k:G,∫x:LondonGroupSites g k→E,F k x ∂Measure.pi (fun _:LondonGroupSites g k=>μ):=by
  let e:=londonPartitionEquiv (E:=E) g
  let f:=fun x:(k:G)→LondonGroupSites g k→E=>∏k:G,F k (x k)
  have hp:=actual_london_group_partition_measure μ g
  have hF:Integrable f (Measure.pi (fun k:G=>Measure.pi (fun _:LondonGroupSites g k=>μ))):=Integrable.fintype_prod_dep hI
  refine ⟨hp.integrable_comp_of_integrable hF,?_⟩
  change (∫x:S→E,f (e x) ∂Measure.pi (fun _:S=>μ))=_
  rw [hp.integral_comp' f]
  exact integral_fintype_prod_eq_prod F

def londonPartitionProduct (g:S→G)(W:(k:G)→(LondonGroupSites g k→E)→ℝ)(x:S→E):ℝ:=
    ∏k:G,W k (londonGroupRestriction g x k)

/-- Exact physical normalization of a correlated product over
disjoint groups. Each factor can have arbitrary internal
entanglement; no atom-wise independence is assumed. -/
theorem actual_london_partition_product_norm (g:S→G)
    (W:(k:G)→(LondonGroupSites g k→E)→ℝ)
    (hW:∀k,MemLp (W k) 2 (Measure.pi (fun _:LondonGroupSites g k=>μ)))
    (hN:∀k,(∫x:LondonGroupSites g k→E,(W k x)^2 ∂Measure.pi (fun _:LondonGroupSites g k=>μ))=1):
    MemLp (londonPartitionProduct g W) 2 (Measure.pi (fun _:S=>μ)) ∧
    (∫x:S→E,(londonPartitionProduct g W x)^2 ∂Measure.pi (fun _:S=>μ))=1:=by
  have H:=actual_london_group_partition_product_integral μ g (fun k x=>(W k x)^2) (fun k=>(hW k).integrable_sq)
  have hEq:(fun x:S→E=>(londonPartitionProduct g W x)^2)=
      (fun x:S→E=>∏k:G,(W k (londonGroupRestriction g x k))^2):=by funext x;unfold londonPartitionProduct;rw [Finset.prod_pow]
  have hMeas:AEStronglyMeasurable (londonPartitionProduct g W) (Measure.pi (fun _:S=>μ)):=by
    unfold londonPartitionProduct
    let γ:=Measure.pi (fun k:G=>Measure.pi (fun _:LondonGroupSites g k=>μ))
    let e:=londonPartitionEquiv (E:=E) g
    have hp:=actual_london_group_partition_measure μ g
    have HH:AEStronglyMeasurable (fun x:(k:G)→LondonGroupSites g k→E=>∏k:G,W k (x k)) γ:=by
      have H:=Finset.aestronglyMeasurable_prod (Finset.univ:Finset G) (fun k _=>(hW k).1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ k))
      convert H using 1
      funext x;simp [Function.comp_def,Function.eval]
    exact HH.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  refine ⟨(memLp_two_iff_integrable_sq hMeas).2 (hEq ▸ H.1),?_⟩
  rw [hEq,H.2];simp [hN]

#print axioms actual_london_group_partition_measure
#print axioms actual_london_group_partition_product_integral
#print axioms actual_london_partition_product_norm
end
end LondonLower
