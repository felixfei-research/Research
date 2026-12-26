import IntegratedFBMActualKernelExpansion
namespace IntegratedFBM
noncomputable section
open Set Filter
open scoped Topology BigOperators

theorem actual_normalized_product_continuous {H κ : ℝ}
    (hH : 0<H) (hH' : H<1) (hκ : 0≤κ) :
    Continuous (normalizedLampertiProduct H κ) := by
  change Continuous (fun x => normalizedLampertiKernel H x * lampertiEulerProduct κ x)
  exact (actual_kernel_continuous hH hH').mul (actual_lamperti_euler_continuous hκ)

theorem actual_normalized_product_zero {H κ : ℝ}
    (hH : 0<H) (hH' : H<1) :
    normalizedLampertiProduct H κ 0 = 1 := by
  unfold normalizedLampertiProduct normalizedLampertiKernel
  have S : 0<Real.sin (Real.pi*H) := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hH)
    (by nlinarith [mul_lt_mul_of_pos_left hH' Real.pi_pos])
  simp [ne_of_gt S]

theorem actual_normalized_product_positive {H κ x : ℝ}
    (hH : 0<H) (hH' : H<1) (hκ : 0≤κ) :
    0<normalizedLampertiProduct H κ x := by
  change 0<normalizedLampertiKernel H x*lampertiEulerProduct κ x
  rw [actual_lamperti_euler_eq_exp hκ]
  exact mul_pos (normalizedLampertiKernel_pos hH hH') (Real.exp_pos _)

theorem actual_normalized_product_even (H κ x : ℝ) :
    normalizedLampertiProduct H κ (-x)=normalizedLampertiProduct H κ x := by
  unfold normalizedLampertiProduct normalizedLampertiKernel
  simp [mul_neg,Real.cosh_neg,Real.sinh_neg]

theorem actual_kernel_coeff_complement (H : ℝ) :
    lampertiKernelCoeff (1-H)=lampertiKernelCoeff H := by
  unfold lampertiKernelCoeff
  rw [show Real.pi*(1-H)=Real.pi-Real.pi*H by ring,Real.sin_pi_sub]

theorem actual_normalized_product_complement (H κ x : ℝ) :
    normalizedLampertiProduct (1-H) κ x=normalizedLampertiProduct H κ x := by
  unfold normalizedLampertiProduct
  rw [normalizedLampertiKernel_complement]

theorem actual_normalized_product_expansion {H κ : ℝ}
    (hH : 0<H) (hH' : H<1) (hκ : 0≤κ) :
    ∃ C δ : ℝ, 0≤C ∧ 0<δ ∧ δ≤1 ∧ ∀ x, |x|≤δ →
      |normalizedLampertiProduct H κ x-(1+lampertiQuadratic (lampertiKernelCoeff H) κ*x^2)|≤C*|x|^4 := by
  obtain ⟨C₁,δ₁,hC₁,hδ₁,hδ₁one,hK⟩ := actual_kernel_expansion hH hH'
  obtain ⟨C₂,δ₂,hC₂,hδ₂,hδ₂one,hP⟩ := actual_lamperti_euler_expansion hκ
  let b := lampertiKernelCoeff H
  let A := lampertiSumCoeff κ
  let δ := min δ₁ δ₂
  have hA : 0≤A := actual_lamperti_sum_coeff_nonneg κ
  have hδ : 0<δ := lt_min hδ₁ hδ₂
  have hδone : δ≤1 := (min_le_left _ _).trans hδ₁one
  refine ⟨C₁*(1+A+C₂)+(1+|b|)*C₂+|b| *A,δ,by positivity,hδ,hδone,?_⟩
  intro x hx
  let k := normalizedLampertiKernel H x
  let e := lampertiEulerProduct κ x
  have hk : |k-(1+b*x^2)|≤C₁*|x|^4 := hK x (hx.trans (min_le_left _ _))
  have he : |e-(1+A*x^2)|≤C₂*|x|^4 := hP x (hx.trans (min_le_right _ _))
  have hx1 : |x|≤1 := hx.trans hδone
  have hx2 : |x|^2≤1 := pow_le_one₀ (abs_nonneg _) hx1
  have hx4 : |x|^4≤1 := pow_le_one₀ (abs_nonneg _) hx1
  have hxsq : x^2≤1 := by rw [←sq_abs]; exact hx2
  have hb : |1+b*x^2|≤1+|b| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg x),abs_one]
    linarith [mul_le_mul_of_nonneg_left hxsq (abs_nonneg b)]
  have hab : |1+A*x^2|≤1+A := by
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hxsq hA]
  have heabs : |e|≤1+A+C₂ := by
    calc
      _=|(e-(1+A*x^2))+(1+A*x^2)| := by congr 1; ring
      _≤|e-(1+A*x^2)|+|1+A*x^2| := abs_add_le _ _
      _≤1+A+C₂ := by
        linarith [mul_le_mul_of_nonneg_left hx4 hC₂]
  have R1 : |(k-(1+b*x^2))*e| ≤ C₁*(1+A+C₂)*|x|^4 := by
    rw [abs_mul]
    calc
      _≤(C₁*|x|^4)*(1+A+C₂) := mul_le_mul hk heabs (abs_nonneg _) (by positivity)
      _=_ := by ring
  have R2 : |(1+b*x^2)*(e-(1+A*x^2))|≤(1+|b|)*C₂*|x|^4 := by
    rw [abs_mul]
    calc
      _≤(1+|b|)*(C₂*|x|^4) := mul_le_mul hb he (abs_nonneg _) (by positivity)
      _=_ := by ring
  have R3 : |b*A*x^4|=|b| *A*|x|^4 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hA,abs_pow]
  change |k*e-(1+(b+A)*x^2)|≤_
  rw [show k*e-(1+(b+A)*x^2)=
      (k-(1+b*x^2))*e+(1+b*x^2)*(e-(1+A*x^2))+b*A*x^4 by ring]
  refine (abs_add_le _ _).trans ?_
  have H := abs_add_le ((k-(1+b*x^2))*e) ((1+b*x^2)*(e-(1+A*x^2)))
  nlinarith [H,R1,R2,R3]

/-- Actual uniform dilation, no continuity or local fourth-order remainder
premises; only the classical separate positive power-tail estimates remain. -/
theorem actual_complementary_dilation_from_tails
    {H κ₁ κ₂ T c₁ c₂ : ℝ} (hH : 0<H) (hH' : H<1)
    (hκ₁ : 0≤κ₁) (hκ : κ₁<κ₂)
    (hT : 0<T) (hc₁ : 0<c₁) (hc₂ : 0<c₂)
    (hTail₁ : ∀ x, T≤|x| → c₁*|x|^(-(1+2*κ₁))≤normalizedLampertiProduct H κ₁ x)
    (hTail₂ : ∀ x, T≤|x| → normalizedLampertiProduct (1-H) κ₂ x≤c₂*|x|^(-(1+2*κ₂))) :
    ∃ s : ℝ, 1<s ∧ s≤2 ∧ ∀ x,
      normalizedLampertiProduct (1-H) κ₂ (x/s)≤normalizedLampertiProduct H κ₁ x := by
  have hk₂ : 0≤κ₂ := hκ₁.trans hκ.le
  have hH₂ : 0<1-H := by linarith
  have hH₂' : 1-H<1 := by linarith
  obtain ⟨C₁,δ₁,hC₁,hδ₁,_,hN₁⟩ := actual_normalized_product_expansion hH hH' hκ₁
  obtain ⟨C₂,δ₂,hC₂,hδ₂,_,hN₂⟩ := actual_normalized_product_expansion hH₂ hH₂' hk₂
  rw [actual_kernel_coeff_complement] at hN₂
  exact complementary_lamperti_products_have_uniform_strict_dilation hH hH' hκ₁ hκ
    (actual_normalized_product_continuous hH hH' hκ₁)
    (actual_normalized_product_continuous hH₂ hH₂' hk₂)
    hC₁ hC₂ (lt_min hδ₁ hδ₂) hT hc₁ hc₂
    (fun x hx => hN₁ x (hx.trans (min_le_left _ _)))
    (fun x hx => hN₂ x (hx.trans (min_le_right _ _))) hTail₁ hTail₂

theorem actual_same_hurst_dilation_from_tails
    {H κ₁ κ₂ T c₁ c₂ : ℝ} (hH : 0<H) (hH' : H<1)
    (hκ₁ : 0≤κ₁) (hκ : κ₁<κ₂)
    (hT : 0<T) (hc₁ : 0<c₁) (hc₂ : 0<c₂)
    (hTail₁ : ∀ x, T≤|x| → c₁*|x|^(-(1+2*κ₁))≤normalizedLampertiProduct H κ₁ x)
    (hTail₂ : ∀ x, T≤|x| → normalizedLampertiProduct H κ₂ x≤c₂*|x|^(-(1+2*κ₂))) :
    ∃ s : ℝ, 1<s ∧ s≤2 ∧ ∀ x,
      normalizedLampertiProduct H κ₂ (x/s)≤normalizedLampertiProduct H κ₁ x := by
  simp_rw [←actual_normalized_product_complement H κ₂] at hTail₂ ⊢
  exact actual_complementary_dilation_from_tails hH hH' hκ₁ hκ hT hc₁ hc₂ hTail₁ hTail₂

end
end IntegratedFBM
#print axioms IntegratedFBM.actual_normalized_product_zero
#print axioms IntegratedFBM.actual_normalized_product_positive
#print axioms IntegratedFBM.actual_normalized_product_even
#print axioms IntegratedFBM.actual_normalized_product_continuous
#print axioms IntegratedFBM.actual_normalized_product_expansion
#print axioms IntegratedFBM.actual_complementary_dilation_from_tails
#print axioms IntegratedFBM.actual_same_hurst_dilation_from_tails
