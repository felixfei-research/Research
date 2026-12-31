import GarrigueEnsemblePushEqual
import GarrigueDensityOperatorPositive

noncomputable section
open scoped InnerProductSpace
open Set Filter
namespace GarrigueFull
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι:Type*}

theorem ensembleOperator_range_closedSubspace (a:ι→H) (ha:Summable (fun i=>‖a i‖^2))
    (S:Submodule ℂ H) (hS:IsClosed (S:Set H)) (hA:∀ i,a i∈S) :
    ∀ x,ensembleOperator a x∈S := by
  intro x
  have hSum:=ensembleOperator_apply_sum a ha x
  have hFin:∀ s:Finset ι,(∑ i∈s,⟪a i,x⟫_ℂ • a i)∈S:=
    fun s=>S.sum_mem fun i _=>S.smul_mem _ (hA i)
  exact hS.mem_of_tendsto hSum (Eventually.of_forall hFin)

theorem ensembleOperator_zero_orthogonal (a:ι→H) (ha:Summable (fun i=>‖a i‖^2))
    (S:Submodule ℂ H) (hA:∀ i,a i∈S) {x:H} (hx:x∈Sᗮ) : ensembleOperator a x=0 := by
  have hSum:=ensembleOperator_apply_sum a ha x
  have hzero:∀ i,⟪a i,x⟫_ℂ • a i=0:=fun i=>by
    have he:⟪a i,x⟫_ℂ=0:=(Submodule.mem_orthogonal _ _).mp hx _ (hA i)
    rw [he,zero_smul]
  have h0:HasSum (fun i=>⟪a i,x⟫_ℂ • a i) 0:=by simpa only [hzero] using (hasSum_zero:HasSum (fun _:ι=>(0:H)) 0)
  exact hSum.unique h0

#print axioms ensembleOperator_range_closedSubspace
#print axioms ensembleOperator_zero_orthogonal
end GarrigueFull
