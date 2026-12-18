import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
open Set MeasureTheory
namespace EllipsoidTrace
noncomputable section
def factor (a t : ℝ) := a^2+t
def product (a b c t : ℝ) := factor a t * factor b t * factor c t
def W (a b c t : ℝ) := Real.sqrt (product a b c t)
def invWeight (a b c t : ℝ) := a*b*c / W a b c t
def density (x a b c t : ℝ) := 1/(factor x t*W a b c t)
def diagonal (x a b c T : ℝ) := (a*b*c/2) * ∫ t in 0..T, density x a b c t

theorem factor_pos {a t : ℝ} (ha : 0<a) (ht : 0≤t) : 0 < factor a t := by
  unfold factor
  positivity
theorem W_pos {a b c t : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : 0≤t) :
    0 < W a b c t := Real.sqrt_pos.2
      (mul_pos (mul_pos (factor_pos ha ht) (factor_pos hb ht)) (factor_pos hc ht))

theorem factor_deriv (a t : ℝ) : HasDerivAt (factor a) 1 t := by
  simpa [factor] using (hasDerivAt_const t (a^2)).add (hasDerivAt_id t)

theorem W_deriv (a b c t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : 0≤t) :
    HasDerivAt (W a b c)
      (W a b c t / 2 * (1/factor a t+1/factor b t+1/factor c t)) t := by
  have ha' := ne_of_gt (factor_pos ha ht)
  have hb' := ne_of_gt (factor_pos hb ht)
  have hc' := ne_of_gt (factor_pos hc ht)
  have hp : product a b c t ≠ 0 := mul_ne_zero (mul_ne_zero ha' hb') hc'
  have hw := ne_of_gt (W_pos ha hb hc ht)
  have hsq : (W a b c t)^2 = product a b c t := Real.sq_sqrt
    (mul_nonneg (mul_nonneg (factor_pos ha ht).le (factor_pos hb ht).le) (factor_pos hc ht).le)
  have heq : (1*factor b t+factor a t*1)*factor c t + factor a t*factor b t*1 =
      product a b c t*(1/factor a t+1/factor b t+1/factor c t) := by
    unfold product
    field_simp
  have h := (((factor_deriv a t).mul (factor_deriv b t)).mul (factor_deriv c t)).sqrt hp
  change HasDerivAt (W a b c)
    (((1*factor b t+factor a t*1)*factor c t + factor a t*factor b t*1)/(2*W a b c t)) t at h
  rw [heq,← hsq] at h
  convert h using 1
  field_simp

theorem invWeight_deriv (a b c t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : 0≤t) :
    HasDerivAt (invWeight a b c)
      (-(a*b*c/2)*(density a a b c t+density b a b c t+density c a b c t)) t := by
  have ha' := ne_of_gt (factor_pos ha ht)
  have hb' := ne_of_gt (factor_pos hb ht)
  have hc' := ne_of_gt (factor_pos hc ht)
  have hw := ne_of_gt (W_pos ha hb hc ht)
  have h := ((W_deriv a b c t ha hb hc ht).inv hw).const_mul (a*b*c)
  unfold invWeight density
  simp only [div_eq_mul_inv] at *
  convert h using 1
  field_simp

theorem initial_weight (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    invWeight a b c 0 = 1 := by
  have hp := mul_pos (mul_pos ha hb) hc
  have hw : W a b c 0 = a*b*c := by
    unfold W product factor
    simp only [add_zero]
    rw [show a^2*b^2*c^2=(a*b*c)^2 by ring,Real.sqrt_sq hp.le]
  simp [invWeight,hw,ne_of_gt hp]

theorem integralDensity (x a b c T : ℝ)
    (hx : 0<x) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hT : 0≤T) :
    IntervalIntegrable (density x a b c) volume 0 T := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hT]
  have hfac (y : ℝ) : Continuous (factor y) := continuous_const.add continuous_id
  have hw : Continuous (W a b c) := ((hfac a).mul (hfac b) |>.mul (hfac c)).sqrt
  unfold density
  exact continuousOn_const.div ((hfac x).mul hw).continuousOn
    (fun t ht => mul_ne_zero (ne_of_gt (factor_pos hx ht.1)) (ne_of_gt (W_pos ha hb hc ht.1)))

theorem finite_trace (a b c T : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hT : 0≤T) :
    diagonal a a b c T + diagonal b a b c T + diagonal c a b c T =
      1-invWeight a b c T := by
  have hia := integralDensity a a b c T ha ha hb hc hT
  have hib := integralDensity b a b c T hb ha hb hc hT
  have hic := integralDensity c a b c T hc ha hb hc hT
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := invWeight a b c)
    (f' := fun t => -(a*b*c/2)*(density a a b c t+density b a b c t+density c a b c t))
    (a := 0) (b := T)
    (fun t ht => invWeight_deriv a b c t ha hb hc (by simpa only [min_eq_left hT] using ht.1))
    (((hia.add hib).add hic).const_mul _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hia.add hib) hic,
    intervalIntegral.integral_add hia hib, initial_weight a b c ha hb hc] at hi
  unfold diagonal
  linarith only [hi]

#print axioms invWeight_deriv
#print axioms finite_trace
end
end EllipsoidTrace
