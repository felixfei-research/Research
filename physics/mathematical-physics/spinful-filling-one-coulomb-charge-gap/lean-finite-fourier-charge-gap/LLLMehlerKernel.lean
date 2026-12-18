import LLLMehlerSeries
import LLLOscillator

open MeasureTheory
namespace LLLCharge
noncomputable section

theorem osc_product (n : ℕ) (x y : ℝ) :
    oscillator n x * oscillator n y =
      (Real.exp (-(x^2+y^2)/2)/(Real.sqrt Real.pi * (n.factorial : ℝ))) *
        (GinibreWall.herm n).eval (GinibreWall.sN 1*x) *
        (GinibreWall.herm n).eval (GinibreWall.sN 1*y) := by
  have hs : 0 < GinibreWall.sN 1 := by unfold GinibreWall.sN; positivity
  have hs2 : GinibreWall.sN 1 ^ 2 = 2 := by
    unfold GinibreWall.sN
    simp only [mul_one]
    exact Real.sq_sqrt (by norm_num)
  have hN : oscillatorNorm n ^ 2 = Real.sqrt Real.pi * (n.factorial : ℝ)/2^n := by
    unfold oscillatorNorm
    apply Real.sq_sqrt
    positivity
  have hn2 : (GinibreWall.sN 1)⁻¹ ^ n * (GinibreWall.sN 1)⁻¹ ^ n = ((2:ℝ)^n)⁻¹ := by
    rw [← mul_pow, ← pow_two, inv_pow, hs2, inv_pow]
  have hE : Real.exp (-x^2/2) * Real.exp (-y^2/2) = Real.exp (-(x^2+y^2)/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold oscillator GinibreWall.pN
  calc
    _ = ((GinibreWall.sN 1)⁻¹ ^ n * (GinibreWall.sN 1)⁻¹ ^ n) /
        (oscillatorNorm n)^2 * (Real.exp (-x^2/2) * Real.exp (-y^2/2)) *
        (GinibreWall.herm n).eval (GinibreWall.sN 1*x) *
        (GinibreWall.herm n).eval (GinibreWall.sN 1*y) := by ring
    _ = _ := by
      rw [hn2,hN,hE]
      field_simp

theorem GC_one_eq_gaussRoot : GC 1 = gaussRoot := by
  have H := GinibreWall.ip_herm 0 0
  simp [GinibreWall.ip,GinibreWall.herm] at H
  unfold GC gc
  simp only [Polynomial.eval_one,one_mul,integral_complex_ofReal]
  rw [H, ← Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have E : gaussRoot = (Real.sqrt (2*Real.pi) : ℂ) := by
    unfold gaussRoot
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity : 0≤2*Real.pi)]
    push_cast
    norm_num
  exact E.symm

theorem mehler_midpoint_exponent {r : ℝ} (hr : 0<r) (hr' : r<1) (x y : ℝ) :
    -(x^2+y^2)/2 +
      (r*(GinibreWall.sN 1*x)*(GinibreWall.sN 1*y) -
        r^2*((GinibreWall.sN 1*x)^2+(GinibreWall.sN 1*y)^2)/2)/(1-r^2) =
    -(mehlerBeta r)*((x+y)/2)^2 - (mehlerAlpha r)*(y-x)^2 := by
  have hs2 : GinibreWall.sN 1 ^ 2 = 2 := by
    unfold GinibreWall.sN
    simp only [mul_one]
    exact Real.sq_sqrt (by norm_num)
  have hD : (1-r^2) ≠ 0 := by nlinarith [mul_nonneg hr.le (sub_pos.mpr hr').le]
  have h1 : 1-r ≠ 0 := (sub_pos.mpr hr').ne'
  have h2 : 1+r ≠ 0 := by linarith
  unfold mehlerBeta mehlerAlpha
  rw [mul_pow,mul_pow,hs2]
  calc
    _ = -(x^2+y^2)/2 + (r*2*x*y-r^2*(2*x^2+2*y^2)/2)/(1-r^2) := by
      congr 2
      linear_combination r*x*y*hs2
    _ = _ := by field_simp; ring

#print axioms osc_product
#print axioms GC_one_eq_gaussRoot
#print axioms mehler_midpoint_exponent
end
end LLLCharge

namespace LLLCharge
open MeasureTheory
noncomputable section

theorem complex_sqrt_cast {a : ℝ} (ha : 0≤a) :
    (a : ℂ)^(1/2 : ℂ) = (Real.sqrt a : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha]
  norm_num

theorem mehler_amplitude {r : ℝ} (hr : 0<r) (hr' : r<1) :
    (1 : ℂ) / ((Real.sqrt Real.pi : ℂ) * (gaussRoot)^2) * gaussRoot *
      ((2*(Real.pi : ℂ)/(1-(r : ℂ)^2))^(1/2 : ℂ)) =
      (1-(r : ℂ))⁻¹ / ((Real.pi : ℂ)/(mehlerBeta r : ℂ))^(1/2 : ℂ) := by
  have hrm : 0<1-r := sub_pos.mpr hr'
  have hrp : 0<1+r := by linarith
  have hD : 0<1-r^2 := by nlinarith
  have hb : 0<mehlerBeta r := mehler_beta_pos hr hr'
  have hπ := Real.pi_pos
  have hsπ := (Real.sqrt_pos.2 hπ).ne'
  have hg : gaussRoot = (Real.sqrt (2*Real.pi) : ℂ) := by
    unfold gaussRoot
    rw [show (2 * (Real.pi : ℂ)) = ((2*Real.pi : ℝ) : ℂ) by push_cast; norm_num,
      complex_sqrt_cast (by positivity)]
  have hDcast : (1-(r : ℂ)^2) = ((1-r^2:ℝ):ℂ) := by push_cast; rfl
  have hrcast : (1-(r : ℂ)) = ((1-r:ℝ):ℂ) := by push_cast; rfl
  rw [hg,hDcast,hrcast]
  rw [show (2*(Real.pi : ℂ)/((1-r^2:ℝ):ℂ)) = ((2*Real.pi/(1-r^2):ℝ):ℂ) by push_cast; norm_num,
    ← Complex.ofReal_div,complex_sqrt_cast (by positivity),complex_sqrt_cast (by positivity)]
  norm_cast
  rw [Real.sqrt_div (by positivity : 0≤2*Real.pi), Real.sqrt_div hπ.le]
  let u := Real.sqrt (1-r)
  let v := Real.sqrt (1+r)
  have hu : 0<u := Real.sqrt_pos.2 hrm
  have hv : 0<v := Real.sqrt_pos.2 hrp
  have hu2 : u^2 = 1-r := Real.sq_sqrt hrm.le
  have hD' : Real.sqrt (1-r^2) = u*v := by
    rw [show 1-r^2=(1-r)*(1+r) by ring,Real.sqrt_mul hrm.le]
  have hb' : Real.sqrt (mehlerBeta r) = u/v := by
    unfold mehlerBeta
    rw [Real.sqrt_div hrm.le]
  rw [hD',hb']
  rw [← hu2]
  field_simp

/-- Literal normalized Hermite expansion of the closed Gaussian whose
Weyl characteristic and physical midpoint Poisson formula are checked. -/
theorem actual_normalized_mehler_kernel {r : ℝ} (hr : 0<r) (hr' : r<1) (x y : ℝ) :
    (∑' n : ℕ, (r : ℂ)^n * (oscillator n x : ℂ) * (oscillator n y : ℂ)) =
      closedGaussianKernel r x y := by
  let X := GinibreWall.sN 1*x
  let Y := GinibreWall.sN 1*y
  let e : ℂ := Complex.exp (-((x : ℂ)^2+(y : ℂ)^2)/2)
  let sc : ℂ := (Real.sqrt Real.pi : ℂ)*(GC 1)^2
  have hG : GC 1 ≠ 0 := by
    rw [GC_one_eq_gaussRoot]
    unfold gaussRoot
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero (by norm_num)
      (by exact_mod_cast Real.pi_pos.ne')))
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hsc : sc ≠ 0 := mul_ne_zero hπ (pow_ne_zero _ hG)
  have E (n : ℕ) : (r : ℂ)^n * (oscillator n x : ℂ) * (oscillator n y : ℂ) =
      (e/sc) * (((r : ℂ)^n/(n.factorial : ℂ)) *
        (↑((GinibreWall.herm n).eval X) : ℂ) *
        (↑((GinibreWall.herm n).eval Y) : ℂ) * (GC 1)^2) := by
    rw [mul_assoc,← Complex.ofReal_mul,osc_product]
    push_cast [Complex.ofReal_exp]
    dsimp [e,sc,X,Y]
    have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  simp_rw [E,tsum_mul_left,actual_mehler_series hr.le hr' X Y]
  dsimp [e,sc]
  rw [GC_one_eq_gaussRoot]
  have h := mehler_amplitude hr hr'
  unfold closedGaussianKernel
  rw [show Complex.exp (-((x:ℂ)^2+(y:ℂ)^2)/2) /
        ((Real.sqrt Real.pi : ℂ)*gaussRoot^2) *
        (gaussRoot * (2*(Real.pi : ℂ)/(1-(r : ℂ)^2))^(1/2 : ℂ) *
          Complex.exp (((r : ℂ)*(X : ℂ)*(Y : ℂ) -
          (r : ℂ)^2*((X : ℂ)^2+(Y : ℂ)^2)/2)/(1-(r : ℂ)^2))) =
        (1 / ((Real.sqrt Real.pi : ℂ)*gaussRoot^2) * gaussRoot *
          (2*(Real.pi : ℂ)/(1-(r : ℂ)^2))^(1/2 : ℂ)) *
        (Complex.exp (-((x:ℂ)^2+(y:ℂ)^2)/2) *
          Complex.exp (((r : ℂ)*(X : ℂ)*(Y : ℂ) -
          (r : ℂ)^2*((X : ℂ)^2+(Y : ℂ)^2)/2)/(1-(r : ℂ)^2))) by ring]
  rw [h,← Complex.exp_add]
  congr 2
  exact_mod_cast mehler_midpoint_exponent hr hr' x y

#print axioms actual_normalized_mehler_kernel
end
end LLLCharge
