import LLLLandauGraphLinear
namespace LLLCharge
noncomputable section
open MeasureTheory Complex Set
open scoped Topology

theorem landau_complex_pdx_zero {J : ℝ × ℝ → ℂ} (hJ : ContDiff ℝ 1 J)
    {L : ℝ} (hL : 0≤L) (hperiod : ∀ y, J (L,y)=J (0,y)) :
    ∫ p, landauDx J p ∂landauSquareMeasure L = 0 := by
  have hc : Continuous (landauDx J) :=
    (hJ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hInt := landau_square_integrable hc L
  unfold landauSquareMeasure at hInt ⊢
  rw [integral_prod _ hInt,integral_integral_swap (f := fun x y => landauDx J (x,y)) hInt]
  have E (y : ℝ) : ∫ x, landauDx J (x,y) ∂landauLineMeasure L = 0 := by
    unfold landauLineMeasure
    rw [← intervalIntegral.integral_of_le hL]
    rw [intervalIntegral.integral_deriv_eq_sub' (fun x => J (x,y))]
    · rw [hperiod, sub_self]
    · funext x; exact (landau_partial_x ((hJ.differentiable (by norm_num)) (x,y))).deriv
    · intro x _; exact (hJ.differentiable (by norm_num)).differentiableAt.comp x (differentiableAt_id.prodMk (differentiableAt_const _))
    · exact (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
  simp only [E,integral_zero]

theorem landau_complex_pdy_zero {J : ℝ × ℝ → ℂ} (hJ : ContDiff ℝ 1 J)
    {L : ℝ} (hL : 0≤L) (hperiod : ∀ x, J (x,L)=J (x,0)) :
    ∫ p, landauDy J p ∂landauSquareMeasure L = 0 := by
  have hc : Continuous (landauDy J) :=
    (hJ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hInt := landau_square_integrable hc L
  unfold landauSquareMeasure at hInt ⊢
  rw [integral_prod _ hInt]
  have E (x : ℝ) : ∫ y, landauDy J (x,y) ∂landauLineMeasure L = 0 := by
    unfold landauLineMeasure
    rw [← intervalIntegral.integral_of_le hL]
    rw [intervalIntegral.integral_deriv_eq_sub' (fun y => J (x,y))]
    · rw [hperiod, sub_self]
    · funext y; exact (landau_partial_y ((hJ.differentiable (by norm_num)) (x,y))).deriv
    · intro y _; exact (hJ.differentiable (by norm_num)).differentiableAt.comp y ((differentiableAt_const _).prodMk differentiableAt_id)
    · exact (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
  simp only [E,integral_zero]

theorem landau_Dx_mul {f g : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    landauDx (g*f)=landauDx g*f+g*landauDx f := by
  funext p
  obtain ⟨x,y⟩ := p
  have A := landau_partial_x ((hg.mul hf) (x,y))
  have B := (landau_partial_x (hg (x,y))).mul (landau_partial_x (hf (x,y)))
  exact A.unique B

theorem landau_Dy_mul {f g : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    landauDy (g*f)=landauDy g*f+g*landauDy f := by
  funext p
  obtain ⟨x,y⟩ := p
  have A := landau_partial_y ((hg.mul hf) (x,y))
  have B := (landau_partial_y (hg (x,y))).mul (landau_partial_y (hf (x,y)))
  exact A.unique B

theorem landau_weak_Dx_smooth {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) {L : ℝ} (hL : 0≤L)
    (hb : ∀ y, g (L,y)=0 ∧ g (0,y)=0) :
    (∫ p, g p*landauDx f p ∂landauSquareMeasure L) =
      -(∫ p, landauDx g p*f p ∂landauSquareMeasure L) := by
  have H := landau_complex_pdx_zero ((hg.mul hf).of_le (by norm_num : (1:WithTop ℕ∞)≤2))
    hL (fun y => by simp [(hb y).1,(hb y).2])
  change (∫ p, landauDx (g*f) p ∂landauSquareMeasure L)=0 at H
  rw [landau_Dx_mul (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))] at H
  have A := landau_square_integrable ((landau_partial_x_contDiff hg).continuous.mul hf.continuous) L
  have B := landau_square_integrable (hg.continuous.mul (landau_partial_x_contDiff hf).continuous) L
  have E := integral_add A B
  simp only [Pi.add_apply] at H
  rw [← add_eq_zero_iff_eq_neg']
  exact E.symm.trans H

theorem landau_weak_Dy_smooth {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) {L : ℝ} (hL : 0≤L)
    (hb : ∀ x, g (x,L)=0 ∧ g (x,0)=0) :
    (∫ p, g p*landauDy f p ∂landauSquareMeasure L) =
      -(∫ p, landauDy g p*f p ∂landauSquareMeasure L) := by
  have H := landau_complex_pdy_zero ((hg.mul hf).of_le (by norm_num : (1:WithTop ℕ∞)≤2))
    hL (fun x => by simp [(hb x).1,(hb x).2])
  change (∫ p, landauDy (g*f) p ∂landauSquareMeasure L)=0 at H
  rw [landau_Dy_mul (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))] at H
  have A := landau_square_integrable ((landau_partial_y_contDiff hg).continuous.mul hf.continuous) L
  have B := landau_square_integrable (hg.continuous.mul (landau_partial_y_contDiff hf).continuous) L
  have E := integral_add A B
  simp only [Pi.add_apply] at H
  rw [← add_eq_zero_iff_eq_neg']
  exact E.symm.trans H

#print axioms landau_weak_Dx_smooth
#print axioms landau_weak_Dy_smooth
end
end LLLCharge
