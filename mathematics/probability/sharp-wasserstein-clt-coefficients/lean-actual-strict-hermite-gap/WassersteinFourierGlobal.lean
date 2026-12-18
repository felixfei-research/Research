import WassersteinFourierPrimitive
import WassersteinFourierBound

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1800000

def edgeDiff (n : ℕ) (u : ℝ) :=
  charFun (normalizedSumLaw n) u - gaussChar u * (1+edgeLeading n u)
def cdfFourierErr (n : ℕ) (u : ℝ) := edgeDiff n u / (scale n : ℂ) / iFreq u
def edgePoly (r : ℝ) := 5+4*r^2+3*r^3+r^5+2*r^6+r^7

theorem edgeDiff_basic (n : ℕ) (hn : 0<n) (u : ℝ) :
    ‖edgeDiff n u‖ ≤ Real.exp (-u^2/4) * (2+scale n * |u|^3) := by
  calc
    _ ≤ ‖charFun (normalizedSumLaw n) u‖ + ‖gaussChar u * (1+edgeLeading n u)‖ :=
      norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_mul,gaussChar_norm]
      have he : Real.exp (-u^2/2) ≤ Real.exp (-u^2/4) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
      have h := (norm_add_le (1:ℂ) (edgeLeading n u)).trans
        (add_le_add (le_of_eq norm_one) (leading_norm n u))
      have h₂ := mul_le_mul he h (norm_nonneg _) (Real.exp_nonneg _)
      linarith [true_normalized_gaussian_envelope n hn u]

theorem norm_iFreq (u : ℝ) : ‖iFreq u‖ = |u| := by
  simp [iFreq,norm_mul,Complex.norm_real,Real.norm_eq_abs]

theorem cdfFourierErr_dominated (n : ℕ) (hn : 0<n) (u : ℝ) :
    ‖cdfFourierErr n u‖ ≤ Real.exp (-u^2/4)*edgePoly |u| := by
  let t := scale n
  let r := |u|
  let W := Real.exp (-u^2/4)
  have ht : 0<t := scale_pos n hn
  have ht1 : t≤1 := scale_le_one n hn
  have hr0 : 0≤r := abs_nonneg _
  have hp : 0≤edgePoly r := by unfold edgePoly; positivity
  by_cases hu : u=0
  · subst u
    simp [cdfFourierErr,iFreq,edgePoly]
  have hr : 0<r := abs_pos.mpr hu
  have E : ‖cdfFourierErr n u‖ = ‖edgeDiff n u‖/(t*r) := by
    rw [cdfFourierErr,norm_div,norm_div,norm_iFreq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_div]
  rw [E, div_le_iff₀ (mul_pos ht hr)]
  by_cases hz : ‖freqStep n u‖ ≤ 1/2
  · by_cases hx : ‖edgeLeading n u + edgeRemainder n u‖ ≤ 1
    · apply (local_edge_fourier_error n hn u hz hx).trans
      have hW : Real.exp (-u^2/2) ≤ W := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
      have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
      have hx' : t*r^3+t^2*r^4/8 ≤ t*(r^3+r^4) := by
        nlinarith only [mul_le_mul_of_nonneg_right ht2 (pow_nonneg hr0 4), mul_nonneg ht.le (pow_nonneg hr0 4)]
      have hs := pow_le_pow_left₀ (by positivity : 0≤t*r^3+t^2*r^4/8) hx' 2
      change Real.exp (-u^2/2)*((t*r^3+t^2*r^4/8)^2+t^2*r^4/8) ≤ W*edgePoly r*(t*r)
      refine (mul_le_mul_of_nonneg_right hW (by positivity)).trans ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have hm := mul_le_mul_of_nonneg_right ht2 (by positivity : 0≤(r^3+r^4)^2+r^4/8)
      have hh : (t*r^3+t^2*r^4/8)^2+t^2*r^4/8 ≤ t*((r^3+r^4)^2+r^4/8) := by
        nlinarith [hs,hm]
      apply hh.trans
      unfold edgePoly
      nlinarith [mul_nonneg ht.le hr0,mul_nonneg ht.le (pow_nonneg hr0 3),
        mul_nonneg ht.le (pow_nonneg hr0 4)]
    · apply (edgeDiff_basic n hn u).trans
      have hx0 : 1 < t*r^3+t^2*r^4/8 :=
        (lt_of_not_ge hx).trans_le ((norm_add_le _ _).trans
          (add_le_add (leading_norm n u) (scaled_log_remainder_bound n hn u hz)))
      have ht2 : t^2 ≤ t := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
      have hh : 1 ≤ t*(r^3+r^4) := by
        nlinarith only [hx0, mul_le_mul_of_nonneg_right ht2 (pow_nonneg hr0 4), mul_nonneg ht.le (pow_nonneg hr0 4)]
      change W*(2+t*r^3) ≤ W*edgePoly r*(t*r)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      unfold edgePoly
      nlinarith [mul_nonneg (by linarith : 0≤t) hr0,
        mul_nonneg ht.le (pow_nonneg hr0 4),mul_nonneg ht.le (pow_nonneg hr0 6),
        mul_nonneg ht.le (pow_nonneg hr0 7),mul_nonneg ht.le (pow_nonneg hr0 8)]
  · apply (edgeDiff_basic n hn u).trans
    have hs : 1≤Real.sqrt 2 := by simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤2 by norm_num)
    have h : 1/2 < t*r/Real.sqrt 2 := by
      have H := lt_of_not_ge hz
      rwa [freqStep_norm] at H
    have htr : 1/2 ≤ t*r := by
      have h' := (lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2))).mp h
      linarith
    change W*(2+t*r^3) ≤ W*edgePoly r*(t*r)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    unfold edgePoly
    nlinarith [mul_nonneg ht.le (pow_nonneg hr0 3),mul_nonneg ht.le (pow_nonneg hr0 4),
      mul_nonneg ht.le (pow_nonneg hr0 6),mul_nonneg ht.le (pow_nonneg hr0 7),
      mul_nonneg ht.le (pow_nonneg hr0 8)]

end HermiteGap
