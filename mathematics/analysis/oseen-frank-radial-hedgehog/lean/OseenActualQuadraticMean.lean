import OseenActualQuadraticRemainder
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Real Set MeasureTheory intervalIntegral
noncomputable section
namespace OseenRecovery

theorem flatQuadraticMean (a d : ℝ) :
    (∫ ξ in 0..2*Real.pi,flatQuadratic a d ξ)/(2*Real.pi)=4*d^2-6*a*d+2*a^2 := by
  have hcos : (∫ ξ in 0..2*Real.pi,Real.cos ξ^2)=Real.pi := by
    change (∫ ξ in 0..2*Real.pi,Real.cos ξ^(0+2:ℕ))=_
    rw [integral_cos_pow]
    norm_num [Real.sin_two_pi, intervalIntegral.integral_const,smul_eq_mul] <;> ring
  let A := 4*(d*a-a^2)+8*(a-d)^2+10*a^2
  have hq : ∀ ξ,flatQuadratic a d ξ=A*Real.cos ξ^2-5*a^2 := by
    intro ξ; unfold flatQuadratic; dsimp [A]; rw [Real.cos_two_mul]; ring
  have heq : (∫ ξ in 0..2*Real.pi,flatQuadratic a d ξ)=A*Real.pi-5*a^2*(2*Real.pi) := by
    simp_rw [hq]
    rw [intervalIntegral.integral_sub ((continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable (μ:=volume) 0 _) intervalIntegral.intervalIntegrable_const,
      intervalIntegral.integral_const_mul,hcos,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    ring
  rw [heq]
  dsimp [A]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem flatMeanQuadraticError (a d : ℝ) (hq:|a|+|d|≤1) :
    |flatMean a d (5*a^2/8)-(4*d^2-6*a*d+2*a^2)|≤100*(|a|+|d|)^4 := by
  rw [←flatQuadraticMean a d]
  unfold flatMean
  have hq0 : Continuous (flatQuadratic a d) := by unfold flatQuadratic; fun_prop
  have hf := flatProfile_continuous a d (5*a^2/8)
  rw [←sub_div,←intervalIntegral.integral_sub (hf.intervalIntegrable (μ:=volume) 0 _) (hq0.intervalIntegrable (μ:=volume) 0 _)]
  have h := norm_integral_le_of_norm_le_const (a:=0) (b:=2*Real.pi)
    (f:=fun ξ=>flatProfile a d (5*a^2/8) ξ-flatQuadratic a d ξ)
    (C:=100*(|a|+|d|)^4) (fun ξ _ => by simpa only [Real.norm_eq_abs] using flatQuadraticRemainder a d ξ hq)
  have hp : 0<2*Real.pi := by positivity
  simp only [Real.norm_eq_abs,sub_zero,abs_of_pos hp] at h
  rw [abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).2 h

#print axioms flatMeanQuadraticError
end OseenRecovery
