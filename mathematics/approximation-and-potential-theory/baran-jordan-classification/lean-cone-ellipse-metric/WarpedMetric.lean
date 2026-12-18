import ConeEllipse

noncomputable section
namespace BaranSpin
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ballMetric (y d : E) : ℝ :=
  ‖d‖^2 + ⟪y,d⟫^2/(1-‖y‖^2)

theorem coneMetric_warped_exact (p q : ℝ) (y d : E)
    (hp : 0 < p) (h1 : p < 1) (hy : ‖y‖ < 1) :
    coneMetricFormula p (p • y) q (q • y + p • d) =
      q^2/(p*(1-p)) + p*ballMetric y d := by
  have hnorm : ‖q • y+p • d‖^2 =
      q^2*‖y‖^2+2*q*p*⟪y,d⟫+p^2*‖d‖^2 := by
    calc
      _ = ⟪q • y+p • d,q • y+p • d⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = _ := by
        simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
          real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
        rw [real_inner_comm d y]
        ring
  have hD : 1-‖y‖^2 ≠ 0 := ne_of_gt (by nlinarith [norm_nonneg y])
  have hQ : 1-p ≠ 0 := (sub_pos.mpr h1).ne'
  unfold coneMetricFormula ballMetric
  rw [hnorm]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp.le, mul_pow,
    real_inner_smul_left,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [show p^2 - p^2*‖y‖^2 = p^2*(1-‖y‖^2) by ring]
  field_simp
  <;> ring
#print axioms coneMetric_warped_exact
end BaranSpin
end
