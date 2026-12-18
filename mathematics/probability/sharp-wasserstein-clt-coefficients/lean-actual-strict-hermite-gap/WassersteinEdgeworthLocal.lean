import WassersteinEdgeworth

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal NNReal
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1200000

def edgeLeading (n : ℕ) (u : ℝ) : ℂ :=
  ((scale n*hermiteA:ℝ):ℂ)*((u:ℂ)*Complex.I)^3

def edgeRemainder (n : ℕ) (u : ℝ) : ℂ :=
  let z := freqStep n u
  n*(Complex.log (1-z)⁻¹-(z+z^2/2+z^3/3))

theorem normalized_true_local_log (n : ℕ) (hn : 0<n) (u : ℝ)
    (hu : ‖freqStep n u‖ ≤ 1/2) :
    charFun (normalizedSumLaw n) u =
      Complex.exp (-((u:ℂ)^2)/2) * Complex.exp (edgeLeading n u + edgeRemainder n u) := by
  let z : ℂ := freqStep n u
  have hz : ‖z‖ < 1 := lt_of_le_of_lt hu (by norm_num)
  have h1 : 1-z ≠ 0 := by
    intro h
    have hz' : z=1 := by linear_combination -h
    simpa [hz'] using hz
  have hNc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hRs : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  have hRn : (Real.sqrt (n:ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  have h2 : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hn2 : (Real.sqrt (n:ℝ) : ℂ)^2 = n := by exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ)≤n)
  have hz2 : n*z^2/2 = -((u:ℂ)^2)/4 := by
    have hi := Complex.I_sq
    unfold z freqStep scale
    push_cast
    rw [mul_pow,hi,div_pow,mul_pow,inv_pow,hn2,h2]
    field_simp <;> ring
  have hz3 : n*z^3/3 = edgeLeading n u := by
    have hD : ((Real.sqrt (n:ℝ):ℝ):ℂ)^3 = n * Real.sqrt (n:ℝ) := by
      rw [pow_succ,hn2]
    have hE : ((Real.sqrt 2:ℝ):ℂ)^3 = 2 * Real.sqrt 2 := by rw [pow_succ,h2]
    unfold z freqStep edgeLeading scale hermiteA
    push_cast
    rw [mul_pow,div_pow,mul_pow,inv_pow,hD,hE,mul_pow]
    field_simp <;> ring
    <;> ring
  rw [normalized_closed_char n hn u]
  change Complex.exp (-((u:ℂ)^2)/4) * (Complex.exp (-z)*(1-z)⁻¹)^n = _
  rw [← Complex.exp_log (inv_ne_zero h1), ← Complex.exp_add, ← Complex.exp_nat_mul]
  simp only [← Complex.exp_add]
  congr 1
  unfold edgeRemainder
  change -((u:ℂ)^2)/4 + n * (-z + Complex.log (1-z)⁻¹) =
    -((u:ℂ)^2)/2 + (edgeLeading n u + n * (Complex.log (1-z)⁻¹-(z+z^2/2+z^3/3)))
  linear_combination hz2 + hz3

theorem normalized_log_remainder_bound (n : ℕ) (u : ℝ) (hu : ‖freqStep n u‖ ≤ 1/2) :
    ‖edgeRemainder n u‖ ≤ (n:ℝ)*‖freqStep n u‖^4/2 := by
  unfold edgeRemainder
  rw [norm_mul,Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (oneMinusInvLog_remainder hu) (by positivity : 0≤(n:ℝ))).trans_eq (by ring)

end HermiteGap
