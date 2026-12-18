import GinibreEdgeLaplace

open NormedSpace MeasureTheory Filter Set Matrix
open scoped ENNReal Topology Real Matrix ComplexConjugate InnerProductSpace
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1800000

/-- The limiting marked correlations factor into the unmarked correlations and the
density of independent exponential marks with rate (2a). -/
theorem edge_limiting_marks_factor (K : ℝ → ℝ → ℂ) (a : ℝ) (k : ℕ) (f : Fin k → ℝ × ℝ) :
    (Matrix.of (fun i j => edgeMarkedKernel K a (f i).1 (f i).2 (f j).1 (f j).2)).det =
      (∏ i, ((2*a*Real.exp (-2*a*(f i).1):ℝ):ℂ)) *
        (Matrix.of (fun i j => K (f i).2 (f j).2)).det := by
  let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of (fun i j => K (f i).2 (f j).2)
  let L (i : Fin k) : ℂ := (Real.exp (-a*(f i).1):ℂ) *
    Complex.exp (-(Real.sqrt 2 * (f i).1 : ℝ)*Complex.I)
  let R (i : Fin k) : ℂ := ((2*a*Real.exp (-a*(f i).1):ℝ):ℂ) *
    Complex.exp ((Real.sqrt 2 * (f i).1 : ℝ)*Complex.I)
  have ho : (Matrix.of (fun i j => edgeMarkedKernel K a (f i).1 (f i).2 (f j).1 (f j).2)) =
      Matrix.diagonal L * A * Matrix.diagonal R := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    unfold A L R edgeMarkedKernel
    simp only [Matrix.of_apply]
    push_cast
    have hR : -(a:ℂ)*(↑(f i).1+↑(f j).1) = -(a:ℂ)*↑(f i).1 + -(a:ℂ)*↑(f j).1 := by ring
    have hI : -(↑(Real.sqrt 2)*(↑(f i).1-↑(f j).1))*Complex.I =
        -(↑(Real.sqrt 2)*↑(f i).1)*Complex.I + (↑(Real.sqrt 2)*↑(f j).1)*Complex.I := by ring
    rw [hR,hI,Complex.exp_add,Complex.exp_add]
    ring
  rw [ho,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  change _ = _ * A.det
  rw [mul_right_comm,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  unfold L R
  push_cast
  have hh : Complex.exp (-(↑(Real.sqrt 2)*↑(f i).1)*Complex.I) *
      Complex.exp ((↑(Real.sqrt 2)*↑(f i).1)*Complex.I) = 1 := by
    rw [← Complex.exp_add,neg_mul,neg_add_cancel,Complex.exp_zero]
  have hr : Complex.exp (-(2:ℂ)*a*↑(f i).1) =
      Complex.exp (-(a:ℂ)*↑(f i).1) * Complex.exp (-(a:ℂ)*↑(f i).1) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hr]
  linear_combination (2*(a:ℂ)*(Complex.exp (-(a:ℂ)*↑(f i).1))^2)*hh

#print axioms edge_limiting_marks_factor
end
end GinibreWall
