import RobinTightGraphCompact
import RobinAmbientLinearMap
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
variable {dim:ℕ}
theorem zero_extend_inner (D:Region dim) (u v:BulkL2 D.carrier) :
    ⟪zeroExtendLp D u,zeroExtendLp D v⟫_ℝ=⟪u,v⟫_ℝ := by
  have H:=congrArg (fun x:ℝ=>x^2) (zero_extend_norm D (u+v))
  dsimp only at H
  rw [zero_extend_add,norm_add_sq_real,norm_add_sq_real,zero_extend_norm,zero_extend_norm] at H
  linarith
theorem global_mass_orthonormal (D:Region dim) {N:ℕ} (u:Fin N→H1 D)
    (h:Orthonormal ℝ (H1Mass D∘u)) : Orthonormal ℝ (globalH1Mass D∘u) := by
  rw [orthonormal_iff_ite] at h ⊢
  intro i j
  change ⟪zeroExtendLp D (H1Mass D (u i)),zeroExtendLp D (H1Mass D (u j))⟫_ℝ=_
  exact (zero_extend_inner D _ _).trans (h i j)
theorem orthonormal_of_strong_limit {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N:ℕ} (u:ℕ→Fin N→H) (v:Fin N→H)
    (hO:∀ n,Orthonormal ℝ (u n)) (h:∀ i,Tendsto (fun n=>u n i) atTop (𝓝 (v i))) :
    Orthonormal ℝ v := by
  rw [orthonormal_iff_ite]
  intro i j
  have H:Tendsto (fun n=>⟪u n i,u n j⟫_ℝ) atTop (𝓝 ⟪v i,v j⟫_ℝ):= (h i).inner (h j)
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr fun n=>(orthonormal_iff_ite.mp (hO n) i j).symm)
#print axioms zero_extend_inner
#print axioms global_mass_orthonormal
#print axioms orthonormal_of_strong_limit
end RobinFull
