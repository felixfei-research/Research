import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

open MeasureTheory Set
namespace VirasoroCritical

noncomputable def circleFourier (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  (∫ x in (0:ℝ)..(2*Real.pi), f x * Complex.exp (-(k:ℂ)*Complex.I*(x:ℂ))) /
   (Complex.ofReal (2*Real.pi))

theorem circleFourier_derivative
    (f f' : ℝ → ℂ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hfc : Continuous f') (hperiod : Function.Periodic f (2*Real.pi))
    (k : ℤ) : circleFourier f' k = (k:ℂ)*Complex.I*circleFourier f k := by
  let c : ℂ := -(k:ℂ)*Complex.I
  let w := fun x : ℝ => Complex.exp (c * (x:ℂ))
  have hw (x : ℝ) : HasDerivAt w (c*w x) x := by
    have H0 : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := by simpa using (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt
    have H := (H0.const_mul c).cexp
    simpa [w,mul_comm] using H
  have hcw : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have h0 : w 0 = 1 := by simp [w]
  have h1 : w (2*Real.pi) = 1 := by
    have he : c * Complex.ofReal (2*Real.pi) = (↑(-k):ℂ)*(2*Real.pi*Complex.I) := by
      push_cast
      unfold c
      ring
    rw [show w (2*Real.pi) = Complex.exp (c * Complex.ofReal (2*Real.pi)) by rfl, he]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  have hp : f (2*Real.pi) = f 0 := by simpa using hperiod 0
  have hI₁ : IntervalIntegrable (fun x => f' x * w x) volume 0 (2*Real.pi) :=
    (hfc.mul hcw).intervalIntegrable _ _
  have hI₂ : IntervalIntegrable (fun x => f x * (c*w x)) volume 0 (2*Real.pi) :=
    (hcf.mul (continuous_const.mul hcw)).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hf x).mul (hw x)) (hI₁.add hI₂)
  simp only [Pi.mul_apply] at hFTC
  rw [intervalIntegral.integral_add hI₁ hI₂, hp, h1,h0,sub_self] at hFTC
  have hrew : (∫ x in (0:ℝ)..(2*Real.pi), f x * (c*w x)) =
      c * (∫ x in (0:ℝ)..(2*Real.pi), f x*w x) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext x
    ring
  rw [hrew] at hFTC
  have H : (∫ x in (0:ℝ)..(2*Real.pi), f' x * w x) =
      (k:ℂ)*Complex.I*(∫ x in (0:ℝ)..(2*Real.pi), f x*w x) := by
    linear_combination hFTC
  unfold circleFourier
  change (∫ x in (0:ℝ)..(2*Real.pi), f' x * w x) / _ =
    (k:ℂ)*Complex.I*((∫ x in (0:ℝ)..(2*Real.pi), f x * w x) / _)
  rw [H]
  ring

#print axioms circleFourier_derivative
end VirasoroCritical

namespace VirasoroCritical
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem circleFourier_eq_haar (f : AddCircle (2*Real.pi) → ℂ) (k : ℤ) :
    circleFourier (fun x : ℝ => f x) k = fourierCoeff f k := by
  rw [fourierCoeff_eq_intervalIntegral f k 0, zero_add]
  unfold circleFourier
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← one_div]
  rw [Complex.real_smul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [smul_eq_mul, fourier_coe_apply]
  push_cast
  have hp : ((Real.pi:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he : Complex.exp (2 * ↑Real.pi * Complex.I * (-↑k) * ↑x / (2 * ↑Real.pi)) =
      Complex.exp (-↑k * Complex.I * ↑x) := by
    congr 1
    field_simp [hp]
  rw [he, mul_comm]

theorem haar_fourier_periodic_derivative
    (f f' : AddCircle (2*Real.pi) → ℂ)
    (hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f y) (f' x) x)
    (hfc : Continuous f') (k : ℤ) :
    fourierCoeff f' k = (k:ℂ)*Complex.I*fourierCoeff f k := by
  rw [← circleFourier_eq_haar, ← circleFourier_eq_haar]
  apply circleFourier_derivative _ _ hf
  · exact hfc.comp (AddCircle.continuous_mk' _)
  · intro x
    exact congrArg f (AddCircle.coe_add_period (2*Real.pi) x)
#print axioms haar_fourier_periodic_derivative
end VirasoroCritical

namespace VirasoroCritical
open AddCircle
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Twice differentiable periodic functions have an absolutely summable
sequence of actual Haar Fourier coefficients. -/
theorem haar_fourier_summable_of_two_derivatives
    (f f' f'' : C(AddCircle (2*Real.pi), ℂ))
    (hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f y) (f' x) x)
    (hf' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f' y) (f'' x) x) :
    Summable (fourierCoeff f) := by
  let C₀ := ‖f''‖
  have hC : ∀ k : ℤ, ‖fourierCoeff f'' k‖ ≤ C₀ := by
    intro k
    unfold fourierCoeff
    have H := norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 2*Real.pi))
      (f := fun x : AddCircle (2*Real.pi) => fourier (-k) x • f'' x) (C := C₀)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_smul, show ‖fourier (-k) x‖ = 1 by simp, one_mul]
        exact ContinuousMap.norm_coe_le_norm f'' x)
    simpa using H
  have hD (k : ℤ) : |(k:ℝ)| ^ 2 * ‖fourierCoeff f k‖ ≤ C₀ := by
    specialize hC k
    rw [haar_fourier_periodic_derivative f' f'' hf' f''.continuous,
        haar_fourier_periodic_derivative f f' hf f'.continuous] at hC
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast] at hC
    rw [pow_two, mul_assoc]
    exact hC
  have Hbase : Summable fun k : ℤ => C₀ * (1 / (k:ℝ)^2) :=
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))).mul_left _
  let e := fun k : ℤ => if k = 0 then ‖fourierCoeff f k‖ else 0
  have he : Summable e := summable_of_ne_finset_zero (s := {0}) (by
    intro k hk
    have hk' : k ≠ 0 := by simpa using hk
    simp [e,hk'])
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (Hbase.add he)
  intro k
  by_cases hk : k = 0
  · subst k
    simp [e]
  · have hk' : 0 < (k:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hk)
    have h := hD k
    rw [sq_abs] at h
    change ‖fourierCoeff f k‖ ≤ C₀ * (1 / (k:ℝ)^2) + e k
    rw [show e k = 0 by simp [e,hk], add_zero, mul_one_div]
    exact (le_div_iff₀ hk').mpr (by nlinarith only [h])
#print axioms haar_fourier_summable_of_two_derivatives
end VirasoroCritical

namespace VirasoroCritical
open AddCircle
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem two_jets_weighted_coefficient_bound (f f' f'' : C(AddCircle (2*Real.pi), ℂ))
    (hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f y) (f' x) x)
    (hf' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f' y) (f'' x) x)
    (k : ℤ) : |(k:ℝ)| ^ 2 * ‖fourierCoeff f k‖ ≤ ‖f''‖ := by
  have hC : ‖fourierCoeff f'' k‖ ≤ ‖f''‖ := by
    unfold fourierCoeff
    have H := norm_integral_le_of_norm_le_const (μ := haarAddCircle (T := 2*Real.pi))
      (f := fun x : AddCircle (2*Real.pi) => fourier (-k) x • f'' x) (C := ‖f''‖)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_smul, show ‖fourier (-k) x‖ = 1 by simp, one_mul]
        exact ContinuousMap.norm_coe_le_norm f'' x)
    simpa using H
  rw [haar_fourier_periodic_derivative f' f'' hf' f''.continuous,
    haar_fourier_periodic_derivative f f' hf f'.continuous] at hC
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast] at hC
  rw [pow_two,mul_assoc]
  exact hC

theorem two_jets_product_majorant (z a b C D : ℝ) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (h1 : z^2*a ≤ C) (h2 : z^2*b ≤ D) :
    2*z*a*b ≤ 2*C*D*(z^3)⁻¹ := by
  rcases hz.eq_or_lt with rfl | h
  · simp
  have H := mul_le_mul h1 h2 (mul_nonneg (sq_nonneg z) hb) hC
  rw [show 2*C*D*(z^3)⁻¹ = (2*C*D)/(z^3) by ring]
  apply (le_div_iff₀ (pow_pos h 3)).2
  calc
    _ = 2 * ((z^2*a)*(z^2*b)) := by ring
    _ ≤ 2 * (C * D) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ = _ := by ring

theorem periodic_pair_majorant
    (f f' f'' g g' g'' : C(AddCircle (2*Real.pi), ℂ))
    (hf : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f y) (f' x) x)
    (hf' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => f' y) (f'' x) x)
    (hg : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g y) (g' x) x)
    (hg' : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g' y) (g'' x) x)
    {C D : ℝ} (hC : ‖f''‖ ≤ C) (hD : ‖g''‖ ≤ D) (k : ℤ) :
    2 * |(k:ℝ)| * ‖fourierCoeff f k‖ * ‖fourierCoeff g k‖ ≤
      2*C*D*(|(k:ℝ)|^3)⁻¹ :=
  two_jets_product_majorant _ _ _ _ _ (abs_nonneg _) (norm_nonneg _) (norm_nonneg _)
    ((norm_nonneg _).trans hC)
    ((two_jets_weighted_coefficient_bound f f' f'' hf hf' k).trans hC)
    ((two_jets_weighted_coefficient_bound g g' g'' hg hg' k).trans hD)

theorem summable_pair_majorant (C D : ℝ) :
    Summable (fun k : ℤ => 2*C*D*(|(k:ℝ)|^3)⁻¹) := by
  apply Summable.mul_left
  have H := Real.summable_abs_int_rpow (b := (3:ℝ)) (by norm_num)
  refine H.congr (fun k => ?_)
  rw [Real.rpow_neg (abs_nonneg _)]
  congr 1
  exact Real.rpow_natCast _ 3
#print axioms periodic_pair_majorant
#print axioms summable_pair_majorant
end VirasoroCritical
