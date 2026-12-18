import GinibreWall

open Set MeasureTheory Filter
open scoped Topology BigOperators

namespace GinibreWall

noncomputable def actualProbability (n : ℕ) (a : ℝ) : ℝ :=
  (∫ z in Set.pi Set.univ (fun _ : Fin n => wall a), dens n z) /
    (∫ z : Fin n → ℂ, dens n z)

noncomputable def normalizedLogProbability (n : ℕ) (a : ℝ) : ℝ :=
  (Real.log (actualProbability n a) + (n:ℝ)^2 * (a^2 + Real.log 2 / 2) +
    (n:ℝ)/2 * Real.log n) / n

/-- Taking logarithms of the actual Gaussian integral probability of the wall
gives the exact normalized quantity needed in the main free-energy limit. -/
theorem actual_log_probability (n : ℕ) (hn : 0 < n) (a : ℝ)
    (hdet : (wallGramExp n n a).det ≠ 0) :
    normalizedLogProbability n a =
      Real.log (2/Real.pi) / 2 + Real.log ‖(wallGramExp n n a).det‖ / n := by
  let A : ℝ := Real.exp (-(n:ℝ)^2*(a^2+Real.log 2/2))
  let B : ℝ := (n:ℝ)^(-(n:ℝ)/2)
  let C : ℝ := (2/Real.pi)^((n:ℝ)/2)
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hπ : (0:ℝ) < 2/Real.pi := by positivity
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.rpow_pos_of_pos hnR _
  have hC : 0 < C := Real.rpow_pos_of_pos hπ _
  have hd : 0 < ‖(wallGramExp n n a).det‖ := norm_pos_iff.mpr hdet
  have he := congrArg norm (ginibre_wall_probability n hn a)
  change ‖(actualProbability n a : ℂ)‖ = ‖((A*B*C:ℝ):ℂ) * (wallGramExp n n a).det‖ at he
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos hA hB) hC)] at he
  unfold normalizedLogProbability
  rw [← Real.log_abs, he, Real.log_mul (mul_pos (mul_pos hA hB) hC).ne' hd.ne',
    Real.log_mul (mul_pos hA hB).ne' hC.ne', Real.log_mul hA.ne' hB.ne']
  dsimp [A,B,C]
  rw [Real.log_exp, Real.log_rpow hnR, Real.log_rpow hπ]
  field_simp
  <;> ring

#print axioms actual_log_probability
end GinibreWall
