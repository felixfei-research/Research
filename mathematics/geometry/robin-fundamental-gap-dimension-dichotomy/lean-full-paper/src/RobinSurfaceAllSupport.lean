import RobinPhysicalSurface
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 850000
theorem surface_covector_supports_all (K : Region dim) {c : Point dim} (hc : c∈K.carrier) :
    ∀ᵐ x ∂radialSurface K c,∀ y∈closure K.carrier,outwardCovector K c x (y-x)≤0 := by
  let S:=closure K.carrier
  obtain ⟨D,hD,hDense⟩:=TopologicalSpace.exists_countable_dense S
  letI : Countable D:=hD.to_subtype
  have H : ∀ᵐ x ∂radialSurface K c,∀ z : D,outwardCovector K c x (z.val.val-x)≤0 :=
    ae_all_iff.mpr (fun z=>surface_covector_supports K hc z.val.property)
  filter_upwards [H] with x hx y hy
  let N:=outwardCovector K c x
  have hC : IsClosed {z : S | N (z.val-x)≤0}:=
    isClosed_le (N.continuous.comp (continuous_subtype_val.sub continuous_const)) continuous_const
  have hSub : D⊆{z : S|N (z.val-x)≤0}:=fun z hz=>hx ⟨z,hz⟩
  have hCl:=closure_minimal hSub hC
  rw [hDense.closure_eq] at hCl
  exact hCl (show (⟨y,hy⟩:S)∈univ from mem_univ _)
#print axioms surface_covector_supports_all
end RobinFull
