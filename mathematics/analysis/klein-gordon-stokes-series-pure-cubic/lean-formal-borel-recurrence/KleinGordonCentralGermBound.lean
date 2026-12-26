import KleinGordonActualBorelUniqueness

open Finset
open scoped BigOperators
namespace KGActual

/-- The actual finite Laurent polynomial Wiener norm, and norm of the two
central Fourier coordinates. -/
noncomputable def fourierL1 (p : Fourier) : ℝ := ∑ n ∈ p.support, ‖p n‖
noncomputable def centralL1 (p : Fourier) : ℝ := ‖p (-1)‖+‖p 1‖

theorem fourierL1_four_modes_le (p : Fourier) :
    ‖p (-3)‖+‖p (-1)‖+‖p 1‖+‖p 3‖ ≤ fourierL1 p := by
  let D : Finset ℤ := {-3,-1,1,3}
  have hs : (∑ n ∈ p.support,‖p n‖) = ∑ n ∈ p.support ∪ D,‖p n‖ := by
    apply Finset.sum_subset Finset.subset_union_left
    intro n _ hn
    have hz : p n=0 := Finsupp.notMem_support_iff.mp hn
    simp [hz]
  have hD : (∑ n ∈ D,‖p n‖) ≤ ∑ n ∈ p.support ∪ D,‖p n‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun _ _ _ => norm_nonneg _)
  rw [← hs] at hD
  simp [D,Finset.sum_insert] at hD
  unfold fourierL1
  linarith

theorem lead_sq_mode_plus (p : Fourier) :
    (leadFourier^2*p) 1 = (-2:ℂ)*p (-1)+4*p 1+(-2:ℂ)*p 3 := by
  rw [leadFourier_sq,add_mul,add_mul]
  change ((AddMonoidAlgebra.single 2 (-2) : Fourier)*p) 1+
    ((AddMonoidAlgebra.single 0 4 : Fourier)*p) 1+
      ((AddMonoidAlgebra.single (-2) (-2) : Fourier)*p) 1=_
  simp [AddMonoidAlgebra.single_mul_apply]

theorem lead_sq_mode_minus (p : Fourier) :
    (leadFourier^2*p) (-1) = (-2:ℂ)*p (-3)+4*p (-1)+(-2:ℂ)*p 1 := by
  rw [leadFourier_sq,add_mul,add_mul]
  change ((AddMonoidAlgebra.single 2 (-2) : Fourier)*p) (-1)+
    ((AddMonoidAlgebra.single 0 4 : Fourier)*p) (-1)+
      ((AddMonoidAlgebra.single (-2) (-2) : Fourier)*p) (-1)=_
  simp [AddMonoidAlgebra.single_mul_apply]

theorem lead_sq_central_actual_bound (p : Fourier) :
    centralL1 (leadFourier^2*p) ≤ 8*fourierL1 p := by
  unfold centralL1
  rw [lead_sq_mode_minus,lead_sq_mode_plus]
  have haux (a b c : ℂ) : ‖(-2:ℂ)*a+4*b+(-2:ℂ)*c‖ ≤
      2*‖a‖+4*‖b‖+2*‖c‖ := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_right (norm_add_le _ _) _).trans ?_
    simp only [norm_mul,norm_neg]
    norm_num
  have h0 := haux (p (-3)) (p (-1)) (p 1)
  have h1 := haux (p (-1)) (p 1) (p 3)
  have hsum := fourierL1_four_modes_le p
  linarith [norm_nonneg (p (-3)),norm_nonneg (p (-1)),norm_nonneg (p 1),norm_nonneg (p 3)]

theorem centralL1_scalar_mul (a : ℂ) (p : Fourier) :
    centralL1 (scalarFourier a*p) = ‖a‖*centralL1 p := by
  unfold centralL1
  simp only [scalarFourier_apply_mul,norm_mul]
  ring

/-- Leading cubic central Borel linearization at degree m≥2. Its factorial
convolution factor is exactly 1/((m+1)(m+2)); division by ξ² shifts it back to
degree m. The actual Fourier norm bound is 8/12=2/3. -/
theorem actual_central_germ_linear_bound (m : ℕ) (hm : 2≤m) (p : Fourier) :
    centralL1 (scalarFourier (1/(((m:ℂ)+1)*((m:ℂ)+2)))*(leadFourier^2*p))
      ≤ (2/3:ℝ)*fourierL1 p := by
  rw [centralL1_scalar_mul]
  have hm' : 2≤(m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < ((m:ℝ)+1)*((m:ℝ)+2) := by positivity
  have hnorm : ‖(1/(((m:ℂ)+1)*((m:ℂ)+2)))‖ =
      1/(((m:ℝ)+1)*((m:ℝ)+2)) := by
    have he : (1/(((m:ℂ)+1)*((m:ℂ)+2))) = ((1/(((m:ℝ)+1)*((m:ℝ)+2)):ℝ):ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hnorm]
  have hden : 12≤((m:ℝ)+1)*((m:ℝ)+2) := by nlinarith [sq_nonneg ((m:ℝ)-2)]
  have hfrac : 1/(((m:ℝ)+1)*((m:ℝ)+2)) ≤ 1/12 := by exact one_div_le_one_div_of_le (by norm_num) hden
  have hL1 : 0≤fourierL1 p := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  calc
    _ ≤ (1/(((m:ℝ)+1)*((m:ℝ)+2)))*(8*fourierL1 p) :=
      mul_le_mul_of_nonneg_left (lead_sq_central_actual_bound p) (by positivity)
    _ ≤ (1/12:ℝ)*(8*fourierL1 p) := mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ = _ := by ring

end KGActual

#print axioms KGActual.lead_sq_central_actual_bound
#print axioms KGActual.actual_central_germ_linear_bound
