import GinibreWall
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped Matrix ComplexConjugate

namespace GinibreWall

/-- The actual finite evaluation matrix pairs against the inverse wall Gram.
The determinant relation is independent of the chosen ordered mode basis. -/
theorem bulk_finite_kernel_joint_density {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F G : Matrix ι ι ℂ) (hG : IsUnit G.det) :
    (Fᴴ * G⁻¹ * F).det * G.det = star F.det * F.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  calc
    star F.det * G⁻¹.det * F.det * G.det =
        (G⁻¹.det * G.det) * (star F.det * F.det) := by ring
    _ = _ := by rw [Matrix.det_nonsing_inv_mul_det _ hG, one_mul]

#print axioms bulk_finite_kernel_joint_density

end GinibreWall
