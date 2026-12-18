import LLLMehlerDouble
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory
namespace LLLCharge
noncomputable section

def complexAffine (x u : ℝ) : ℂ := (x : ℂ)+Complex.I*(u : ℂ)
def gaussianPair (p : ℝ×ℝ) : ℂ := gc p.1 * gc p.2
def exponentArg (r x y : ℝ) (p : ℝ×ℝ) : ℂ :=
  (r : ℂ)*complexAffine x p.1*complexAffine y p.2

def exponentialTerm (r x y : ℝ) (p : ℝ×ℝ) (n : ℕ) : ℂ :=
  gaussianPair p * (exponentArg r x y p)^n / (n.factorial : ℂ)

theorem complexAffine_sq (x u : ℝ) : ‖complexAffine x u‖^2 = x^2+u^2 := by
  unfold complexAffine
  rw [Complex.sq_norm]
  simp [Complex.normSq, pow_two, Complex.mul_re, Complex.mul_im]

theorem exponentArg_norm_bound {r : ℝ} (hr : 0≤r) (x y : ℝ) (p : ℝ×ℝ) :
    ‖exponentArg r x y p‖ ≤ r*(x^2+p.1^2+y^2+p.2^2)/2 := by
  unfold exponentArg
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  have H := sq_nonneg (‖complexAffine x p.1‖ - ‖complexAffine y p.2‖)
  rw [sub_sq,complexAffine_sq,complexAffine_sq] at H
  nlinarith [mul_nonneg hr H]

theorem sum_term_norm_eq (r x y : ℝ) (p : ℝ×ℝ) :
    (∑' n, ‖exponentialTerm r x y p n‖) =
      Real.exp (-(p.1^2+p.2^2)/2) * Real.exp ‖exponentArg r x y p‖ := by
  unfold exponentialTerm
  simp_rw [norm_div,norm_mul,norm_pow,Complex.norm_natCast,mul_div_assoc,tsum_mul_left]
  rw [← congrFun (NormedSpace.exp_eq_tsum_div (𝕂 := ℝ) (𝔸 := ℝ)) ‖exponentArg r x y p‖]
  have E : ‖gaussianPair p‖ = Real.exp (-(p.1^2+p.2^2)/2) := by
    unfold gaussianPair gc GinibreWall.g
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _),← Real.exp_add]
    congr 1
    ring
  rw [E,Real.exp_eq_exp_ℝ]

def seriesBound (r x y : ℝ) (p : ℝ×ℝ) : ℝ :=
  Real.exp (r*(x^2+y^2)/2) *
    (Real.exp (-((1-r)/2)*p.1^2) * Real.exp (-((1-r)/2)*p.2^2))

theorem gaussian_exponential_series_domination {r : ℝ} (hr : 0≤r) (hr' : r<1) (x y : ℝ) :
    Integrable (seriesBound r x y) ((volume : Measure ℝ).prod volume) ∧
    ∀ p, (∑' n, ‖exponentialTerm r x y p n‖) ≤ seriesBound r x y p := by
  constructor
  · have H : Integrable (fun a : ℝ => Real.exp (-((1-r)/2)*a^2)) :=
      integrable_exp_neg_mul_sq (by linarith)
    exact (H.mul_prod H).const_mul _
  · intro p
    rw [sum_term_norm_eq]
    unfold seriesBound
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have H := exponentArg_norm_bound hr x y p; linarith)

#print axioms gaussian_exponential_series_domination
end
end LLLCharge
