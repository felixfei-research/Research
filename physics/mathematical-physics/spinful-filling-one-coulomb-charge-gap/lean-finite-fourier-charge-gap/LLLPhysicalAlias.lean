import LLLGaussianPoisson

namespace LLLCharge
noncomputable section

theorem samplingAmplitude (α a L : ℝ) (hα : 0<α) (ha : 0<a)
    (hL : 0<L) (hdual : a*L=2*Real.pi) :
    (1 / (L/a) / Real.sqrt (α*a^2/Real.pi)) =
      a / Real.sqrt (4*Real.pi*α) := by
  have hp := Real.pi_pos
  have hs : Real.sqrt (α*a^2/Real.pi) = a*Real.sqrt (α/Real.pi) := by
    rw [show α*a^2/Real.pi = a^2*(α/Real.pi) by ring,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hπ : Real.sqrt (α/Real.pi) = Real.sqrt α / Real.sqrt Real.pi :=
    Real.sqrt_div hα.le _
  have hp' : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hα' : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  rw [hs,hπ,show (4*Real.pi*α : ℝ) = 4*(Real.pi*α) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_mul hp.le,
    show Real.sqrt 4 = 2 by norm_num]
  field_simp
  nlinarith [Real.sq_sqrt hp.le, congrArg (fun z : ℝ => z * Real.sqrt α) hdual]

/-- Physical Gaussian midpoint sampling for every coordinate and shift,
with the actual 1/M normalization when M=L/a, aL=2π. -/
theorem physical_midpoint_alias (α a L X : ℝ)
    (hα : 0<α) (ha : 0<a) (hL : 0<L) (hdual : a*L=2*Real.pi) :
    (1 / ((L/a : ℝ) : ℂ)) * (∑' j : ℤ, Complex.exp
        (-(α : ℂ) * ((j : ℂ)*(a : ℂ))^2 +
           Complex.I*(j : ℂ)*(a : ℂ)*(X : ℂ))) =
      ((a / Real.sqrt (4*Real.pi*α) : ℝ) : ℂ) * ∑' j : ℤ,
        Complex.exp (-(((X : ℂ)-(j : ℂ)*(L : ℂ))^2)/(4*(α : ℂ))) := by
  let A := α*a^2/Real.pi
  let B := X/L
  have hA : 0<A := by dsimp [A]; positivity
  have H := gaussian_phase_alias A B hA
  have hc : ((a*L : ℝ) : ℂ) = ((2*Real.pi : ℝ) : ℂ) := congrArg Complex.ofReal hdual
  push_cast at hc
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hπ' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hf (j : ℤ) : -(Real.pi : ℂ)*(A : ℂ)*(j : ℂ)^2 +
      2*(Real.pi : ℂ)*Complex.I*(B : ℂ)*(j : ℂ) =
      -(α : ℂ)*((j : ℂ)*(a : ℂ))^2 + Complex.I*(j : ℂ)*(a : ℂ)*(X : ℂ) := by
    dsimp [A,B]
    push_cast
    rw [← hc]
    field_simp
  have hg (j : ℤ) : -(Real.pi : ℂ)/(A : ℂ)*((j : ℂ)-(B : ℂ))^2 =
      -(((X : ℂ)-(j : ℂ)*(L : ℂ))^2)/(4*(α : ℂ)) := by
    dsimp [A,B]
    push_cast
    have hpi : (Real.pi : ℂ) = (a : ℂ)*(L : ℂ)/2 := by linear_combination -hc / 2
    rw [hpi]
    field_simp
    ring
  simp_rw [hf,hg] at H
  rw [H,← mul_assoc]
  congr 1
  have hcp : (A : ℂ)^(1/2 : ℂ) = (Real.sqrt A : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hA.le]
    norm_num
  rw [hcp]
  have Hamp := samplingAmplitude α a L hα ha hL hdual
  rw [div_eq_mul_one_div] at Hamp
  exact_mod_cast Hamp

#print axioms physical_midpoint_alias
end
end LLLCharge
