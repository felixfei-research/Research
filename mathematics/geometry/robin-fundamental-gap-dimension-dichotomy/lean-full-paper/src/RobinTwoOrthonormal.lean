import RobinQEigenAlgebra
noncomputable section
open scoped InnerProductSpace
namespace RobinFull
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem orthonormal_two_vectors (u v : H) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (h : ⟪u,v⟫_ℝ=0) : Orthonormal ℝ (fun i : Fin 2=>if i=0 then u else v) := by
  rw [orthonormal_iff_ite]
  intro i j
  have h' : ⟪v,u⟫_ℝ=0 := (real_inner_comm u v).trans h
  fin_cases i <;> fin_cases j <;> simp [real_inner_self_eq_norm_sq,hu,hv,h,h']
#print axioms orthonormal_two_vectors
end RobinFull
