import LLLDetectorFubini
import LLLPhysicalAlias
namespace LLLCharge
noncomputable section

theorem mehlerAlpha_beta {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    4 * mehlerAlpha r * mehlerBeta r = 1 := by
  unfold mehlerAlpha mehlerBeta
  have h₁ : 1-r ≠ 0 := (sub_pos.mpr hr').ne'
  have h₂ : 1+r ≠ 0 := by linarith
  field_simp

set_option maxHeartbeats 1000000 in
/-- Poisson inversion on each genuine displacement row; the full physical
midpoint phase is retained before any folding of Fourier indices. -/
theorem actual_midpoint_detector_row {r a L : ℝ} (hr : 0 < r) (hr' : r < 1)
    (ha : 0 < a) (hL : 0 < L) (hdual : a*L=2*Real.pi) (X v : ℝ) :
    (a : ℂ) * (∑' k : ℤ, closedGaussianKernel r
      (X-v/2+(k:ℝ)*L) (X+v/2+(k:ℝ)*L)) =
    (1 / ((L/a : ℝ) : ℂ)) * ∑' j : ℤ,
      gaussianWeylCharacteristic r ((j:ℝ)*a) v *
        Complex.exp (Complex.I * (j:ℂ) * (a:ℂ) * (X:ℂ)) := by
  let A := mehlerAlpha r
  let B := mehlerBeta r
  have hA : 0 < A := by dsimp [A,mehlerAlpha]; exact div_pos (by linarith) (by linarith)
  have hB := mehler_beta_pos hr hr'
  have hAB : 4*A*B = 1 := mehlerAlpha_beta hr hr'
  have hBA : 1/(4*A) = B := by
    apply (div_eq_iff (by positivity : (4*A : ℝ) ≠ 0)).2
    dsimp [B] at hAB ⊢
    linarith only [hAB, show mehlerBeta r * (4*A) = 4*A*mehlerBeta r by ring]
  have hm : L/a > 0 := div_pos hL ha
  have hnorm : 4*Real.pi*A = Real.pi/B := by
    apply (eq_div_iff hB.ne').2
    linear_combination Real.pi * hAB
  let C := (1-(r:ℂ))⁻¹ * Complex.exp (-(A:ℂ)*(v:ℂ)^2)
  have K (k : ℤ) :
      closedGaussianKernel r (X-v/2+(k:ℝ)*L) (X+v/2+(k:ℝ)*L) =
        (C / (Real.sqrt (4*Real.pi*A):ℂ)) *
          Complex.exp (-(B:ℂ)*((X:ℂ)+(k:ℂ)*(L:ℂ))^2) := by
    unfold closedGaussianKernel
    have H₁ : ((X-v/2+(k:ℝ)*L + (X+v/2+(k:ℝ)*L))/2 : ℝ) = X+(k:ℝ)*L := by ring
    have H₂ : X+v/2+(k:ℝ)*L-(X-v/2+(k:ℝ)*L) = v := by ring
    rw [H₁,H₂]
    have hCpow : ((Real.pi : ℂ)/(mehlerBeta r : ℂ))^(1/2 : ℂ) =
        (Real.sqrt (4*Real.pi*A):ℂ) := by
      rw [← Complex.ofReal_div, ← show 4*Real.pi*A=Real.pi/(mehlerBeta r) from hnorm]
      exact complex_sqrt_cast (by positivity)
    rw [hCpow]
    push_cast
    change _ = _
    simp only [sub_eq_add_neg,Complex.exp_add]
    dsimp [C,A,B]
    simp only [sub_eq_add_neg,neg_mul]
    ring
  have Q (j : ℤ) : gaussianWeylCharacteristic r ((j:ℝ)*a) v *
        Complex.exp (Complex.I * (j:ℂ) * (a:ℂ) * (X:ℂ)) =
      C * Complex.exp (-(A:ℂ)*((j:ℂ)*(a:ℂ))^2 + Complex.I*(j:ℂ)*(a:ℂ)*(X:ℂ)) := by
    unfold gaussianWeylCharacteristic
    push_cast
    rw [mul_add,Complex.exp_add,Complex.exp_add]
    dsimp [C,A]
    ring
  simp_rw [K,Q,tsum_mul_left]
  have P := physical_midpoint_alias A a L X hA ha hL hdual
  have P' (k : ℤ) : -(((X:ℂ)-(k:ℂ)*(L:ℂ))^2)/(4*(A:ℂ)) =
      -(B:ℂ)*((X:ℂ)-(k:ℂ)*(L:ℂ))^2 := by
    have H : (1:ℂ)/(4*(A:ℂ)) = (B:ℂ) := by exact_mod_cast hBA
    rw [← H]
    ring
  simp_rw [P'] at P
  have E : (∑' k : ℤ, Complex.exp (-(B:ℂ)*((X:ℂ)-(k:ℂ)*(L:ℂ))^2)) =
      ∑' k : ℤ, Complex.exp (-(B:ℂ)*((X:ℂ)+(k:ℂ)*(L:ℂ))^2) := by
    rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => Complex.exp (-(B:ℂ)*((X:ℂ)-(k:ℂ)*(L:ℂ))^2))]
    apply tsum_congr
    intro k
    simp [sub_neg_eq_add]
  rw [E] at P
  rw [mul_left_comm (1 / ((L/a : ℝ) : ℂ)) C, P]
  push_cast
  ring

theorem absolute_detector_gaussian_images {r L x y : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hL : 1 ≤ L)
    (hx : |x| ≤ L/2) (hy : |y| ≤ L/2) :
    Summable (fun jk : ℤ × ℤ =>
      closedGaussianKernel r (x+(jk.1:ℝ)*L) (y+(jk.2:ℝ)*L)) := by
  let F := fun (jk : ℤ × ℤ) (n : ℕ) =>
    (r:ℂ)^n * oscillator n (x+(jk.1:ℝ)*L) * oscillator n (y+(jk.2:ℝ)*L)
  have H : Summable (fun z : (ℤ × ℤ) × ℕ => ‖F z.1 z.2‖) := by
    convert (absoluteDetectorFubini hr hr' hL hx hy).prod_symm using 1
    funext z
    simp [F, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hr.le]
  obtain ⟨HS,HT⟩ := (summable_prod_of_nonneg (fun z => norm_nonneg (F z.1 z.2))).mp H
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun jk => norm_nonneg _) (fun jk => ?_) HT
  rw [← actual_normalized_mehler_kernel hr hr']
  exact norm_tsum_le_tsum_norm (HS jk)

def imageShear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun uv := (uv.2, uv.2+uv.1)
  invFun jk := (jk.2-jk.1,jk.1)
  left_inv uv := by ext <;> simp
  right_inv jk := by ext <;> simp

/-- The detector's exact entry formula, resolved by image displacement and
Fourier frequency. The midpoint accounts for the half-shift Weyl phase. -/
theorem actual_detector_displacement_fourier {r a L x y : ℝ}
    (hr : 0 < r) (hr' : r < 1) (ha : 0 < a) (hL : 1 ≤ L)
    (hdual : a*L=2*Real.pi) (hx : |x| ≤ L/2) (hy : |y| ≤ L/2) :
    (∑' n, ((r^n * periodize L a n x * periodize L a n y : ℝ) : ℂ)) =
    (1 / ((L/a : ℝ) : ℂ)) * ∑' d : ℤ, ∑' j : ℤ,
      gaussianWeylCharacteristic r ((j:ℝ)*a) (y-x+(d:ℝ)*L) *
        Complex.exp (Complex.I * (j:ℂ) * (a:ℂ) *
          (((x+y+(d:ℝ)*L)/2 : ℝ):ℂ)) := by
  let G := fun jk : ℤ × ℤ => closedGaussianKernel r (x+(jk.1:ℝ)*L) (y+(jk.2:ℝ)*L)
  have HG : Summable G := absolute_detector_gaussian_images hr hr' hL hx hy
  have H : Summable (fun c => G (imageShear c)) := imageShear.summable_iff.mpr HG
  rw [actual_detector_image_expansion hr hr' hL ha.le hx hy]
  change (a:ℂ) * (∑' jk, G jk) = _
  rw [← imageShear.tsum_eq G, H.tsum_prod]
  simp_rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  let X := (x+y+(d:ℝ)*L)/2
  let v := y-x+(d:ℝ)*L
  have K (j : ℤ) : G (imageShear (d,j)) =
      closedGaussianKernel r (X-v/2+(j:ℝ)*L) (X+v/2+(j:ℝ)*L) := by
    change closedGaussianKernel r (x+(j:ℝ)*L) (y+((j+d:ℤ):ℝ)*L) = _
    push_cast
    congr 1 <;> dsimp [X,v] <;> ring
  simp_rw [K]
  rw [tsum_mul_left,tsum_mul_left]

  exact actual_midpoint_detector_row hr hr' ha (by linarith) hdual X v

#print axioms actual_detector_displacement_fourier
#print axioms actual_midpoint_detector_row
end
end LLLCharge
