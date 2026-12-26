import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Set Complex
open scoped Interval
namespace LuRowlettActual

def annulus : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}
noncomputable def logStrip : Set ℂ := Complex.reCLM ⁻¹' Ioo 0 (Real.log 2)

theorem open_annulus : IsOpen annulus := by
  show IsOpen {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem exp_mem_annulus {z : ℂ} (hz : z ∈ logStrip) : Complex.exp z ∈ annulus := by
  change 0 < z.re ∧ z.re < Real.log 2 at hz
  change 1 < ‖Complex.exp z‖ ∧ ‖Complex.exp z‖ < 2
  rw [Complex.norm_exp]
  constructor
  · simpa using Real.exp_lt_exp.mpr hz.1
  · simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_lt_exp.mpr hz.2

noncomputable def liftPoint (t : ℝ) : ℂ :=
  ((Real.log 2 / 2 : ℝ) : ℂ) + (t : ℂ) * I

theorem liftPoint_mem (t : ℝ) : liftPoint t ∈ logStrip := by
  change 0 < (liftPoint t).re ∧ (liftPoint t).re < Real.log 2
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp only [liftPoint, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  constructor <;> linarith

theorem actual_holomorphic_power_lift (f : ℂ → ℂ) (γ : ℝ)
    (hf : DifferentiableOn ℂ f annulus)
    (hn : ∀ z ∈ annulus, ‖f z‖ = ‖z‖ ^ γ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ logStrip,
      f (Complex.exp z) = c * Complex.exp ((γ : ℂ) * z) := by
  let q : ℂ → ℂ := fun z => f (Complex.exp z) / Complex.exp ((γ : ℂ) * z)
  have hcv : Convex ℝ logStrip :=
    (convex_Ioo (0 : ℝ) (Real.log 2)).linear_preimage Complex.reCLM.toLinearMap
  have ho : IsOpen logStrip := isOpen_Ioo.preimage Complex.reCLM.continuous
  have hd : DifferentiableOn ℂ q logStrip := by
    apply DifferentiableOn.div
    · exact hf.comp Complex.differentiable_exp.differentiableOn
        (fun z hz => exp_mem_annulus hz)
    · exact (Complex.differentiable_exp.comp
        ((differentiable_const (c := (γ : ℂ))).mul differentiable_id)).differentiableOn
    · exact fun z _ => Complex.exp_ne_zero _
  have hq (z : ℂ) (hz : z ∈ logStrip) : ‖q z‖ = 1 := by
    dsimp [q]
    rw [norm_div, hn _ (exp_mem_annulus hz), Complex.norm_exp, Complex.norm_exp,
      ← Real.exp_mul]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm z.re]
    exact div_self (Real.exp_ne_zero _)
  let z₀ := liftPoint 0
  have hz₀ : z₀ ∈ logStrip := liftPoint_mem 0
  have hm : IsMaxOn (norm ∘ q) logStrip z₀ := by
    intro z hz
    change ‖q z‖ ≤ ‖q z₀‖
    rw [hq z hz, hq z₀ hz₀]
  have hc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hcv.isPreconnected ho hd hz₀ hm
  refine ⟨q z₀, hq z₀ hz₀, ?_⟩
  intro z hz
  have he := hc hz
  change f (Complex.exp z) / Complex.exp ((γ : ℂ) * z) = q z₀ at he
  exact (div_eq_iff (Complex.exp_ne_zero _)).mp he

theorem actual_annular_holomorphic_obstruction (F : ℂ → ℂ) (γ : ℝ)
    (hlo : -2 < γ) (hhi : γ ≤ -1)
    (hF : DifferentiableOn ℂ F annulus)
    (hn : ∀ z ∈ annulus, ‖deriv F z‖ = ‖z‖ ^ γ) : False := by
  obtain ⟨c, hc, hpow⟩ := actual_holomorphic_power_lift (deriv F) γ
    (hF.deriv open_annulus) hn
  have hcn : c ≠ 0 := by
    intro hab
    simp [hab] at hc
  have hend : Complex.exp (liftPoint (2 * Real.pi)) = Complex.exp (liftPoint 0) := by
    unfold liftPoint
    push_cast
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I]
    simp
  have he := hpow (liftPoint (2 * Real.pi)) (liftPoint_mem _)
  have h0 := hpow (liftPoint 0) (liftPoint_mem _)
  rw [hend, h0] at he
  have hperiod : Complex.exp ((γ : ℂ) * (2 * (Real.pi : ℂ) * I)) = 1 := by
    unfold liftPoint at he
    push_cast at he
    simp only [zero_mul, add_zero] at he
    rw [mul_add, Complex.exp_add, ← mul_assoc] at he
    have hz := mul_ne_zero hcn (Complex.exp_ne_zero ((γ : ℂ) * ((Real.log 2 / 2 : ℝ) : ℂ)))
    apply mul_left_cancel₀ hz
    simpa using he.symm
  obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.mp hperiod
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hgn : γ = (n : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero) hn'
  have hg : γ = -1 := by
    rw [hgn] at hlo hhi ⊢
    have hl : (-2 : ℤ) < n := by exact_mod_cast hlo
    have hh : n ≤ (-1 : ℤ) := by exact_mod_cast hhi
    have hn : n = -1 := by omega
    simp [hn]
  let P : ℝ → ℂ := fun t => F (Complex.exp (liftPoint t))
  have hP : P (2 * Real.pi) = P 0 := by simp only [P, hend]
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi)) :
      HasDerivAt P (I * c) t := by
    let Z : ℂ → ℂ := fun w => ((Real.log 2 / 2 : ℝ) : ℂ) + w * I
    have hZ : HasDerivAt Z I (t : ℂ) := by
      simpa [Z] using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add
        ((Real.log 2 / 2 : ℝ) : ℂ)
    have hE := hZ.cexp
    have hQ : HasDerivAt F (deriv F (Complex.exp (liftPoint t)))
        (Complex.exp (liftPoint t)) :=
      (hF.differentiableAt (open_annulus.mem_nhds (exp_mem_annulus (liftPoint_mem t)))).hasDerivAt
    have hC := (hQ.comp (t : ℂ) hE).comp_ofReal
    change HasDerivAt P (deriv F (Complex.exp (liftPoint t)) *
      (Complex.exp (liftPoint t) * I)) t at hC
    rw [hpow _ (liftPoint_mem t), hg] at hC
    push_cast at hC
    have hprod : c * Complex.exp ((-1 : ℂ) * liftPoint t) *
        (Complex.exp (liftPoint t) * I) = I * c := by
      rw [neg_one_mul, Complex.exp_neg]
      field_simp [Complex.exp_ne_zero (liftPoint t)]
    simpa only [hprod] using hC
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
  rw [hP, sub_self, intervalIntegral.integral_const, sub_zero] at hint
  exact (smul_ne_zero (by positivity : (2 : ℝ) * Real.pi ≠ 0) (mul_ne_zero I_ne_zero hcn)) hint

end LuRowlettActual

#print axioms LuRowlettActual.actual_holomorphic_power_lift
#print axioms LuRowlettActual.actual_annular_holomorphic_obstruction
