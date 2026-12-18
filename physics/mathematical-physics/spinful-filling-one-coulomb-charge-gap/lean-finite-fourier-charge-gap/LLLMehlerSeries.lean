import LLLSeriesDom

open MeasureTheory Polynomial
namespace LLLCharge
noncomputable section

theorem integral_complexAffine_moment (x : ℝ) (n : ℕ) :
    (∫ u : ℝ, gc u * (complexAffine x u)^n) =
      (↑((GinibreWall.herm n).eval x) : ℂ) * GC 1 := by
  have H := actual_hermite_complex_moments x n
  unfold GC at H
  simp only [eval_pow,affC,eval_add,eval_mul,eval_C,eval_X] at H
  simp_rw [complexAffine,mul_comm (gc _)]
  exact H

theorem integrated_exponential_term (r x y : ℝ) (n : ℕ) :
    (∫ p : ℝ×ℝ, exponentialTerm r x y p n ∂((volume : Measure ℝ).prod volume)) =
      ((r : ℂ)^n/(n.factorial : ℂ)) *
        (↑((GinibreWall.herm n).eval x) : ℂ) *
        (↑((GinibreWall.herm n).eval y) : ℂ) * (GC 1)^2 := by
  have E (p : ℝ×ℝ) : exponentialTerm r x y p n =
      ((r : ℂ)^n/(n.factorial : ℂ)) *
        ((gc p.1*(complexAffine x p.1)^n)*(gc p.2*(complexAffine y p.2)^n)) := by
    unfold exponentialTerm gaussianPair exponentArg
    simp only [mul_pow]
    ring
  simp_rw [E,integral_const_mul]
  rw [integral_prod_mul (fun u => gc u * (complexAffine x u)^n)
    (fun v => gc v * (complexAffine y v)^n)]
  simp_rw [integral_complexAffine_moment]
  ring

theorem sum_exponentialTerm (r x y : ℝ) (p : ℝ×ℝ) :
    (∑' n, exponentialTerm r x y p n) = Complex.exp (mehlerExponent r x y p.1 p.2) := by
  unfold exponentialTerm
  simp_rw [mul_div_assoc,tsum_mul_left]
  rw [← congrFun (NormedSpace.exp_eq_tsum_div (𝕂 := ℂ) (𝔸 := ℂ)) (exponentArg r x y p), ← Complex.exp_eq_exp_ℂ]
  unfold gaussianPair gc GinibreWall.g mehlerExponent exponentArg complexAffine
  rw [Complex.ofReal_exp,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem term_norm_summable (r x y : ℝ) (p : ℝ×ℝ) :
    Summable (fun n => ‖exponentialTerm r x y p n‖) := by
  unfold exponentialTerm
  simp_rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,mul_div_assoc]
  have H := NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖exponentArg r x y p‖
  simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using H.mul_left ‖gaussianPair p‖

theorem mehler_exponential_integrable {r : ℝ} (hr : 0≤r) (hr' : r<1) (x y : ℝ) :
    Integrable (fun p : ℝ×ℝ => Complex.exp (mehlerExponent r x y p.1 p.2))
      ((volume : Measure ℝ).prod volume) := by
  obtain ⟨hB,hp⟩ := gaussian_exponential_series_domination hr hr' x y
  refine hB.mono' (by unfold mehlerExponent; fun_prop) ?_
  filter_upwards with p
  rw [← sum_exponentialTerm]
  exact (norm_tsum_le_tsum_norm (term_norm_summable r x y p)).trans (hp p)

/-- Exact convergent Mehler sum derived from the complex Gaussian
moments, with integrable control of the full absolute series. -/
theorem actual_mehler_series {r : ℝ} (hr : 0≤r) (hr' : r<1) (x y : ℝ) :
    (∑' n : ℕ, ((r : ℂ)^n/(n.factorial : ℂ)) *
        (↑((GinibreWall.herm n).eval x) : ℂ) * (↑((GinibreWall.herm n).eval y) : ℂ) *
        (GC 1)^2) =
      gaussRoot*((2*(Real.pi : ℂ)/(1-(r : ℂ)^2))^(1/2 : ℂ)) *
        Complex.exp (((r : ℂ)*(x : ℂ)*(y : ℂ) -
          (r : ℂ)^2*((x : ℂ)^2+(y : ℂ)^2)/2)/(1-(r : ℂ)^2)) := by
  obtain ⟨hB,hp⟩ := gaussian_exponential_series_domination hr hr' x y
  have hm (n : ℕ) : AEStronglyMeasurable (fun p : ℝ×ℝ => exponentialTerm r x y p n)
      ((volume : Measure ℝ).prod volume) := by
    unfold exponentialTerm gaussianPair gc GinibreWall.g exponentArg complexAffine
    fun_prop
  have hf : (∑' n, ∫⁻ p : ℝ×ℝ, ‖exponentialTerm r x y p n‖ₑ ∂((volume : Measure ℝ).prod volume)) ≠ ⊤ := by
    rw [← lintegral_tsum (fun n => (hm n).enorm)]
    apply ne_top_of_le_ne_top hB.hasFiniteIntegral.ne
    apply lintegral_mono
    intro p
    change (∑' n, ‖exponentialTerm r x y p n‖ₑ) ≤ ‖seriesBound r x y p‖ₑ
    have Hs := term_norm_summable r x y p
    simp_rw [← ofReal_norm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) Hs,
      Real.norm_eq_abs, abs_of_nonneg (by unfold seriesBound; positivity)]
    exact ENNReal.ofReal_le_ofReal (hp p)
  simp_rw [← integrated_exponential_term]
  rw [← integral_tsum hm hf]
  simp_rw [sum_exponentialTerm]
  rw [integral_prod _ (mehler_exponential_integrable hr hr' x y)]
  exact mehler_integral_double (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr'.le)]) x y

#print axioms actual_mehler_series
end
end LLLCharge
