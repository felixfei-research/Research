import LLLPhysicalAlias

namespace LLLCharge
noncomputable section

def coulombWeight (q : ℝ) : ℝ :=
  (2*Real.pi/q)*Real.exp (-q^2/2)

def gaussianWeight (r q : ℝ) : ℝ :=
  (1-r)⁻¹ * Real.exp (-((1+r)/(4*(1-r)))*q^2)

theorem precise_coulomb_weight_ratio {r q : ℝ} (hr : 0<r) (hr' : r<1) (hq : 0<q) :
    (gaussianWeight r q)^2 / coulombWeight q =
      ((1-r)⁻¹^2/(2*Real.pi)) * q * Real.exp (-(r/(1-r))*q^2) := by
  unfold gaussianWeight coulombWeight
  rw [mul_pow, ← Real.exp_nat_mul]
  norm_num
  have E : -(2*((1+r)/(4*(1-r))*q^2)) - (-q^2/2) = -(r/(1-r)*q^2) := by
    have hr0 := (sub_pos.mpr hr').ne'
    field_simp
    ring
  rw [← E, Real.exp_sub]
  have hπ := Real.pi_pos.ne'
  have hq' := hq.ne'
  have hex : Real.exp (-q^2/2) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

theorem radial_weight_absorb {c q : ℝ} (hc : 0<c) (hq : 0≤q) :
    q * Real.exp (-c*q^2) ≤ (1+1/c) * Real.exp (-(c/2)*q^2) := by
  have hex := Real.add_one_le_exp ((c/2)*q^2)
  have h : q ≤ (1+1/c) * (1+(c/2)*q^2) := by
    have E : (1+1/c) * (1+(c/2)*q^2)
        = 1+1/c+((c+1)/2)*q^2 := by field_simp
    rw [E]
    have := sq_nonneg (q-1)
    have := mul_nonneg hc.le (sq_nonneg q)
    have : 0≤1/c := by positivity
    nlinarith
  have hb := h.trans (mul_le_mul_of_nonneg_left (by linarith : 1+(c/2)*q^2 ≤
      Real.exp ((c/2)*q^2)) (by positivity : 0≤1+1/c))
  have H := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-c*q^2)).le
  rw [mul_assoc,← Real.exp_add] at H
  convert H using 2 <;> ring

#print axioms precise_coulomb_weight_ratio
#print axioms radial_weight_absorb
end
end LLLCharge
