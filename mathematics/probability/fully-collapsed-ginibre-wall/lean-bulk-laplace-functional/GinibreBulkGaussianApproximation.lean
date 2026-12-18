import GinibreBulkEvaluationGaussian

open MeasureTheory Filter Set Real Complex
open scoped SchwartzMap ENNReal InnerProductSpace ComplexConjugate Topology Real FourierTransform

namespace GinibreWall
noncomputable section
set_option maxHeartbeats 1500000

def bulkGaussianWeight (v δ x : ℝ) := δ⁻¹ * Real.exp (-π * ((x-v)/δ)^2)

def bulkGaussianMoment : ℝ := ∫ t : ℝ, √|t| * Real.exp (-π*t^2)

lemma bulkGaussianMoment_nonneg : 0 ≤ bulkGaussianMoment := by
  unfold bulkGaussianMoment
  exact integral_nonneg (fun _ => by positivity)

lemma bulkGaussianMoment_integrable : Integrable (fun t : ℝ => √|t| * Real.exp (-π*t^2)) := by
  have hG := integrable_exp_neg_mul_sq Real.pi_pos
  have hM := (integrable_mul_exp_neg_mul_sq Real.pi_pos).norm
  apply (hG.add hM).mono' ((by fun_prop : Continuous (fun t : ℝ => √|t| * Real.exp (-π*t^2))).aestronglyMeasurable)
  filter_upwards [] with x
  have h : √|x| ≤ 1+|x| := by
    nlinarith [Real.sq_sqrt (abs_nonneg x),Real.sqrt_nonneg |x|,sq_nonneg (|x|+1/2)]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul,abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg (show 0 ≤ √|x| by positivity)]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq (by ring)

lemma bulkGaussianWeight_mass (v δ : ℝ) (hδ : 0 < δ) :
    (∫ x, bulkGaussianWeight v δ x) = 1 := by
  unfold bulkGaussianWeight
  rw [integral_const_mul]
  change δ⁻¹*(∫ x : ℝ, (fun t : ℝ => Real.exp (-π*t^2)) ((x-v)/δ)) = 1
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-π*(x/δ)^2)) v,
    Measure.integral_comp_div (fun t : ℝ => Real.exp (-π*t^2)) δ,abs_of_nonneg hδ.le,integral_gaussian,
    div_self Real.pi_ne_zero,Real.sqrt_one,smul_eq_mul,mul_one,inv_mul_cancel₀ hδ.ne']

lemma bulkGaussianWeight_moment (v δ : ℝ) (hδ : 0 < δ) :
    (∫ x, √|x-v| * bulkGaussianWeight v δ x) = √δ * bulkGaussianMoment := by
  let ψ : ℝ → ℝ := fun t => √|t| * Real.exp (-π*t^2)
  have hx (x : ℝ) : √|x-v| * bulkGaussianWeight v δ x = (δ⁻¹*√δ)*ψ ((x-v)/δ) := by
    have hx : |x-v| = δ*|(x-v)/δ| := by
      rw [abs_div,abs_of_nonneg hδ.le]
      field_simp [hδ.ne']
    unfold ψ bulkGaussianWeight
    conv_lhs => rw [hx,Real.sqrt_mul hδ.le]
    ring
  simp_rw [hx,integral_const_mul]
  rw [integral_sub_right_eq_self (fun x : ℝ => ψ (x/δ)) v, Measure.integral_comp_div,
    abs_of_nonneg hδ.le,smul_eq_mul,← mul_assoc]
  unfold bulkGaussianMoment
  change (δ⁻¹*√δ*δ)*(∫ t : ℝ, ψ t) = _
  rw [show δ⁻¹*√δ*δ = √δ by field_simp [hδ.ne']]

lemma bulkGaussianLp_pair (v δ : ℝ) (hδ : 0 < δ) (g : 𝓢(ℝ, ℂ)) :
    ⟪bulkSchwartzLp (bulkGaussianMean v δ hδ),bulkSchwartzLp g⟫_ℂ =
      ∫ x, ((bulkGaussianWeight v δ x:ℝ):ℂ) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (bulkGaussianMean v δ hδ) 2 volume,
    SchwartzMap.coeFn_toLp g 2 volume] with x hx hg
  change bulkSchwartzLp (bulkGaussianMean v δ hδ) x = _ at hx
  change bulkSchwartzLp g x = _ at hg
  rw [hx,hg,bulkGaussianMean_apply]
  rw [RCLike.inner_apply, Complex.conj_ofReal]
  unfold bulkGaussianWeight
  ring

theorem bulkGaussianMean_diff (g : 𝓢(ℝ, ℂ)) (v δ : ℝ) (hδ : 0 < δ) :
    ‖g v - ⟪bulkSchwartzLp (bulkGaussianMean v δ hδ),bulkSchwartzLp g⟫_ℂ‖ ≤
      ‖bulkSchwartzLp (bulkD g)‖ * (√δ * bulkGaussianMoment) := by
  let w := bulkGaussianWeight v δ
  have hw (x : ℝ) : 0 ≤ w x := by unfold w bulkGaussianWeight; positivity
  have hI : Integrable w := by
    have h0 : Integrable (bulkGaussianMean v δ hδ : ℝ → ℂ) volume := (bulkGaussianMean v δ hδ).integrable
    have h := h0.re
    apply h.congr
    filter_upwards [] with x
    rw [bulkGaussianMean_apply]
    rfl
  have h1 : Integrable (fun x => (w x:ℂ) * g v) := hI.ofReal.mul_const _
  have h2 : Integrable (fun x => (w x:ℂ) * g x) := by
    have h := bulkSchwartz_mul_integrable (bulkGaussianMean v δ hδ) g
    apply h.congr
    filter_upwards [] with x
    rw [bulkGaussianMean_apply]
    rfl
  rw [bulkGaussianLp_pair]
  change ‖g v - ∫ x, (w x:ℂ) * g x‖ ≤ _
  have heq : g v - (∫ x, (w x:ℂ) * g x) =
      ∫ x, (w x:ℂ)*(g v-g x) := by
    simp_rw [mul_sub]
    rw [integral_sub h1 h2,integral_mul_const,integral_complex_ofReal (f := w)]
    change _ = (((∫ x, bulkGaussianWeight v δ x):ℝ):ℂ) * g v - _
    rw [bulkGaussianWeight_mass v δ hδ,Complex.ofReal_one,one_mul] 
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (h1.sub h2).norm
  have hi' : Integrable (fun x => ‖(w x:ℂ)*(g v-g x)‖) := by simpa [mul_sub] using hi
  have hj : Integrable (fun x => √|x-v| * w x) := by
    let ψ : ℝ → ℝ := fun t => √|t| * Real.exp (-π*t^2)
    have hψ : Integrable ψ := bulkGaussianMoment_integrable
    have ht := ((hψ.comp_div hδ.ne').comp_add_right (-v)).const_mul (δ⁻¹ * √δ)
    apply ht.congr
    filter_upwards [] with x
    change (δ⁻¹*√δ)*ψ ((x + -v)/δ) = _
    rw [← sub_eq_add_neg]
    have hx : |x-v| = δ*|(x-v)/δ| := by
      rw [abs_div,abs_of_nonneg hδ.le]
      field_simp [hδ.ne']
    unfold ψ w bulkGaussianWeight
    conv_rhs => rw [hx,Real.sqrt_mul hδ.le]
    ring
  have hb : ∀ᵐ x : ℝ ∂volume, ‖(w x:ℂ)*(g v-g x)‖ ≤ ‖bulkSchwartzLp (bulkD g)‖ * (√|x-v| * w x) := by
    filter_upwards [] with x
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw x),norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left (bulkSchwartz_sqrt_modulus_of_L2_deriv g v x) (hw x)).trans_eq
      (by ring)
  refine (integral_mono_ae hi' (hj.const_mul _) hb).trans_eq ?_
  rw [integral_const_mul,bulkGaussianWeight_moment v δ hδ]

#print axioms bulkGaussianMean_diff
end
end GinibreWall
