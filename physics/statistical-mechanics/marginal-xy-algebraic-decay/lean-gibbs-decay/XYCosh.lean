import XYContour
open Set Complex
noncomputable section
namespace MarginalXY

def boosted {n : ℕ} (K : Fin n → Fin n → ℝ) (a : Fin n → ℝ) (i j : Fin n) : ℝ :=
  K i j * Real.cosh (a i - a j)

def realEnergy {n : ℕ} (K : Fin n → Fin n → ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∑ p ∈ bonds n, K p.1 p.2 * Real.cos (θ p.1 - θ p.2)

lemma cos_shift_re (t a : ℝ) :
    (Complex.cos ((t:ℂ) + (a:ℂ)*I)).re = Real.cos t * Real.cosh a := by
  rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  simp [Complex.sub_re, Complex.mul_re, ← Complex.ofReal_cos]

theorem shifted_energy_re {n : ℕ} (K : Fin n → Fin n → ℝ) (θ a : Fin n → ℝ) :
    (energy K (fun i => (θ i:ℂ)+(a i:ℂ)*I)).re = realEnergy (boosted K a) θ := by
  unfold energy realEnergy boosted
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [show (θ p.1:ℂ)+(a p.1:ℂ)*I-((θ p.2:ℂ)+(a p.2:ℂ)*I) =
      ((θ p.1-θ p.2:ℝ):ℂ)+((a p.1-a p.2:ℝ):ℂ)*I by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, cos_shift_re]
  ring

theorem actual_shift_norm {n : ℕ} (K : Fin n → Fin n → ℝ) (θ a : Fin n → ℝ) (x y : Fin n) :
    ‖numerator K x y (fun i => (θ i:ℂ)+(a i:ℂ)*I)‖ =
      Real.exp (-(a x-a y)) * Real.exp (realEnergy (boosted K a) θ) := by
  unfold numerator boltzmann
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, shifted_energy_re]
  congr 2
  simp [Complex.mul_re, Complex.mul_im, Complex.sub_im, Complex.add_im]

#print axioms actual_shift_norm
end MarginalXY
