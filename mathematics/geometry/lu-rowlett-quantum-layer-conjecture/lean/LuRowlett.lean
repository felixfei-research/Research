import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory
open scoped Interval
namespace LuRowlett
open Complex
noncomputable def liftedPower (c : ℂ) (ρ γ t : ℝ) : ℂ :=
  c*Complex.exp ((γ:ℂ)*((Real.log ρ:ℂ)+(t:ℂ)*I))
noncomputable def tangent (ρ t : ℝ) : ℂ := I*(ρ:ℂ)*Complex.exp ((t:ℂ)*I)
theorem monodromy_exponent (c : ℂ) (ρ γ : ℝ) (hc : c ≠ 0)
    (hlo : -2 < γ) (hhi : γ ≤ -1)
    (h : liftedPower c ρ γ (2*Real.pi) = liftedPower c ρ γ 0) : γ = -1 := by
  unfold liftedPower at h
  push_cast at h
  simp only [zero_mul, add_zero] at h
  rw [mul_add, Complex.exp_add, ← mul_assoc] at h
  have hz := mul_ne_zero hc (Complex.exp_ne_zero ((γ:ℂ)*(Real.log ρ:ℂ)))
  have he : Complex.exp ((γ:ℂ)*(2*(Real.pi:ℂ)*I)) = 1 := by
    apply mul_left_cancel₀ hz
    simpa using h
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hgn : γ = (n:ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) hp) I_ne_zero) hn
  rw [hgn] at hlo hhi ⊢
  have hl : (-2:ℤ) < n := by exact_mod_cast hlo
  have hh : n ≤ (-1:ℤ) := by exact_mod_cast hhi
  have hₙ : n = -1 := by omega
  simp [hₙ]
theorem period_obstruction (c : ℂ) (ρ γ : ℝ) (hc : c ≠ 0) (hρ : 0 < ρ)
    (hlo : -2 < γ) (hhi : γ ≤ -1)
    (h : liftedPower c ρ γ (2*Real.pi) = liftedPower c ρ γ 0)
    (P : ℝ → ℂ) (hP : P (2*Real.pi) = P 0)
    (hder : ∀ t ∈ Set.uIcc (0:ℝ) (2*Real.pi),
      HasDerivAt P (liftedPower c ρ γ t*tangent ρ t) t) : False := by
  have hg := monodromy_exponent c ρ γ hc hlo hhi h
  have hprod (t : ℝ) : liftedPower c ρ γ t*tangent ρ t = I*c := by
    rw [hg]
    unfold liftedPower tangent
    push_cast
    calc
      _ = I*c*(ρ:ℂ)*(Complex.exp ((-1:ℂ)*((Real.log ρ:ℂ)+(t:ℂ)*I))*Complex.exp ((t:ℂ)*I)) := by ring
      _ = I*c*(ρ:ℂ)*Complex.exp (-(Real.log ρ:ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      _ = _ := by
        rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hρ]
        field_simp [ofReal_ne_zero.mpr hρ.ne']
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) (2*Real.pi)) : HasDerivAt P (I*c) t := by simpa only [hprod] using hder t ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_const.intervalIntegrable (μ := volume) 0 (2*Real.pi))
  rw [hP, sub_self, intervalIntegral.integral_const, sub_zero] at he
  exact (smul_ne_zero (by positivity : (2:ℝ)*Real.pi ≠ 0) (mul_ne_zero I_ne_zero hc)) he
end LuRowlett
#print axioms LuRowlett.monodromy_exponent
#print axioms LuRowlett.period_obstruction
