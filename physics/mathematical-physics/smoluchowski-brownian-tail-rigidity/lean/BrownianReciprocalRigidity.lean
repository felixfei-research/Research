import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

noncomputable section
namespace BrownianCoagulation
open Set

def alpha : ℝ := 1/3

/-- The actual mixed-slope ratio inequality, at the physical Brownian exponent.
No small-perturbation or density assumption enters. -/
theorem actual_ratio_rigidity (a c m M : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hm : 0 < m) (hM : m ≤ M)
    (hl : 1+c*(M/m)^(-alpha) ≤ a*m)
    (hu : a*M ≤ 1+c*(M/m)^alpha) : M=m := by
  let q := M/m
  have hq1 : 1 ≤ q := by dsimp [q]; apply (le_div_iff₀ hm).mpr; simpa using hM
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hqmul : m*q=M := by dsimp [q]; field_simp
  by_contra hne
  have hq : 1 < q := by
    dsimp [q] at *
    exact (lt_div_iff₀ hm).mpr (by simpa using lt_of_le_of_ne hM (Ne.symm hne))
  have ht : 1 < q^alpha := by
    exact Real.one_lt_rpow hq (by norm_num [alpha])
  have ht0 : 0 < q^alpha := Real.rpow_pos_of_pos hq0 _
  have hts : (q^alpha)^2 < q := by
    rw [pow_two, ← Real.rpow_add hq0]
    have he : alpha+alpha<1 := by norm_num [alpha]
    simpa using Real.rpow_lt_rpow_of_exponent_lt hq he
  change 1+c*q^(-alpha) ≤ a*m at hl
  change a*M ≤ 1+c*q^alpha at hu
  rw [← hqmul] at hu
  have hn : q*(1+c*q^(-alpha)) ≤ 1+c*q^alpha := by
    have h := mul_le_mul_of_nonneg_left hl hq0.le
    nlinarith only [h,hu]
  rw [Real.rpow_neg hq0.le] at hn
  have hmul := mul_le_mul_of_nonneg_right hn ht0.le
  have hcancel : (1+c*(q^alpha)⁻¹)*q^alpha = q^alpha+c := by field_simp
  have hleft : (q*(1+c*(q^alpha)⁻¹))*q^alpha = q*(q^alpha+c) := by
    rw [mul_assoc, hcancel]
  rw [hleft] at hmul
  have h1 : 0 < c*(q-(q^alpha)^2) := mul_pos hc (sub_pos.mpr hts)
  have h2 : 0 < q*q^alpha-q^alpha := by nlinarith [mul_pos (sub_pos.mpr hq) ht0]
  nlinarith only [hmul,h1,h2]

/-- Derivative uniform envelope: actual H(s+r)-H(s) lies between m r and M r. -/
theorem actual_reciprocal_envelope {H D : ℝ → ℝ} (m M s r : ℝ)
    (hs : 0 < s) (hr : 0 ≤ r)
    (hD : ∀ x > 0, HasDerivAt H (D x) x)
    (hlo : ∀ x > 0, m ≤ D x) (hhi : ∀ x > 0, D x ≤ M) :
    H s+m*r ≤ H (s+r) ∧ H (s+r) ≤ H s+M*r := by
  have hs2 : 0 < s+r := by linarith
  have hc : ContinuousOn H (Icc s (s+r)) := by
    intro x hx
    exact (hD x (lt_of_lt_of_le hs hx.1)).continuousAt.continuousWithinAt
  have hd : ∀ x ∈ Ioo s (s+r), HasDerivAt H (D x) x := by
    intro x hx
    exact hD x (lt_trans hs hx.1)
  by_cases h : r=0
  · subst r; simp
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
  have hslt : s<s+r := by linarith
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope H D hslt hc hd
  have hx0 := lt_trans hs hx.1
  have heq : H (s+r)-H s=D x*r := by
    have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    have hden : s+r-s=r := by ring
    rw [hden] at he
    exact (div_eq_iff hrp.ne').mp he.symm
  have hl := mul_le_mul_of_nonneg_right (hlo x hx0) hr
  have hu := mul_le_mul_of_nonneg_right (hhi x hx0) hr
  constructor <;> linarith

#print axioms BrownianCoagulation.actual_ratio_rigidity
#print axioms BrownianCoagulation.actual_reciprocal_envelope
end BrownianCoagulation
