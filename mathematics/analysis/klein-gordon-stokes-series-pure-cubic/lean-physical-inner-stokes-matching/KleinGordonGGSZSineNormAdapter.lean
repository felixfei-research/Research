import KleinGordonPhysicalDecayUniqueness

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

/-- For sine-antisymmetric bilateral Fourier coefficients, the exact
Wiener norm equals the sum of the absolute sine coefficients. This is the
normalization connecting GGSZ's l¹ sine series to our Fourier space. -/
theorem ggsz_sine_wiener_norm (v : Wiener) (h : ∀ n : ℤ,v (-n)= -v n) :
    ‖v‖=∑' n : ℕ+,‖(2*Complex.I)*v ((n:ℕ):ℤ)‖ := by
  have h0 : v 0=0 := by have hh := h 0;simp only [neg_zero] at hh;linear_combination hh/2
  have he : ∀ n : ℤ,‖v (-n)‖=‖v n‖ := fun n=>by rw [h n,norm_neg]
  rw [wiener_norm_eq,tsum_int_eq_zero_add_two_mul_tsum_pnat he (wiener_summable v),h0,norm_zero,zero_add]
  have hs : Summable (fun n : ℕ+=>‖v ((n:ℕ):ℤ)‖) :=
    (wiener_summable v).comp_injective (fun a b hab=>by exact Subtype.ext (Int.ofNat_inj.mp hab))
  have h2 : ‖(2:ℂ)‖=2 := by norm_num
  simp only [norm_mul,Complex.norm_I,h2,mul_one,two_smul]
  rw [Summable.tsum_mul_left _ hs]
  ring

/-- GGSZ Theorem 3.3(1), estimate (3.12), controls the unweighted Wiener norm
by the sine l¹ norm of the second τ derivative: n²≥1 on every positive
sine mode, including the derivative of the remainder in z. -/
theorem ggsz_weighted_sine_bound (v : Wiener) (h : ∀ n : ℤ,v (-n)= -v n)
    (hS : Summable (fun n : ℕ+=>((n:ℕ):ℝ)^2*‖(2*Complex.I)*v ((n:ℕ):ℤ)‖)) (B : ℝ)
    (hB : (∑' n : ℕ+,((n:ℕ):ℝ)^2*‖(2*Complex.I)*v ((n:ℕ):ℤ)‖)≤B) : ‖v‖≤B := by
  rw [ggsz_sine_wiener_norm v h]
  have hs : Summable (fun n : ℕ+=>‖v ((n:ℕ):ℤ)‖) :=
    (wiener_summable v).comp_injective (fun a b hab=>by exact Subtype.ext (Int.ofNat_inj.mp hab))
  have hss : Summable (fun n : ℕ+=>‖(2*Complex.I)*v ((n:ℕ):ℤ)‖) := by
    simp only [norm_mul]
    exact hs.mul_left _
  refine (hss.tsum_le_tsum (fun n=> ?_) hS).trans hB
  apply le_mul_of_one_le_left (norm_nonneg _)
  have hn : (1:ℝ)≤((n:ℕ):ℝ) := by exact_mod_cast n.pos
  nlinarith

/-- The two original GGSZ real tails are simultaneously inside the
derivative-estimate domains D_{2θ,4κ}, once x tan(2θ)>4κ. After the
sign change z=−x on the unstable branch their equation is the same. -/
def ggszUnstableDomain (θ κ : ℝ) : Set ℂ :=
  {z | abs z.im > Real.tan θ*z.re+κ}

def ggszStableDomain (θ κ : ℝ) : Set ℂ :=
  {z | -z∈ggszUnstableDomain θ κ}

theorem ggsz_real_axis_domain (θ κ x : ℝ) (hx : Real.tan θ*x>κ) :
    ((-x:ℝ):ℂ)∈ggszUnstableDomain θ κ ∧ (x:ℂ)∈ggszStableDomain θ κ := by
  constructor
  · change abs (((-x:ℝ):ℂ)).im > Real.tan θ*(((-x:ℝ):ℂ)).re+κ
    simp
    linarith
  · change -(x:ℂ)∈ggszUnstableDomain θ κ
    change abs (-(x:ℂ)).im > Real.tan θ*(-(x:ℂ)).re+κ
    simp
    linarith

theorem ggsz_lower_quadrants (θ κ : ℝ) (ht : 0≤Real.tan θ) (z : ℂ)
    (hy : z.im< -κ) :
    (z.re≤0→z∈ggszUnstableDomain θ κ) ∧ (0≤z.re→z∈ggszStableDomain θ κ) := by
  constructor
  · intro hx
    change abs z.im > Real.tan θ*z.re+κ
    have h := mul_nonpos_of_nonneg_of_nonpos ht hx
    have hY := neg_le_abs z.im
    linarith
  · intro hx
    change abs (-z).im > Real.tan θ*(-z).re+κ
    rw [Complex.neg_im,Complex.neg_re,abs_neg]
    have h := mul_nonpos_of_nonneg_of_nonpos ht (neg_nonpos.mpr hx)
    have hY := neg_le_abs z.im
    linarith

end KGActual
#print axioms KGActual.ggsz_sine_wiener_norm
#print axioms KGActual.ggsz_weighted_sine_bound
#print axioms KGActual.ggsz_real_axis_domain
#print axioms KGActual.ggsz_lower_quadrants
