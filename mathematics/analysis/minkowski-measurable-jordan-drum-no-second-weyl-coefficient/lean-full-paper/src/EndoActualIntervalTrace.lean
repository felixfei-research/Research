import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
open Set MeasureTheory
open scoped Interval
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1000000

theorem actual_interval_trace_left {a : ℝ} (ha : 0<a) (f df : ℝ→ℝ)
    (hc : Continuous f) (hdc : Continuous df)
    (hd : ∀ x, HasDerivAt f (df x) x) :
    a*(f 0)^2 ≤ (∫ x in (0:ℝ)..a,(f x)^2) +
      2*a*(∫ x in (0:ℝ)..a,|f x*df x|) := by
  let P : ℝ→ℝ := fun x => -(f x)^2+2*(a-x)*f x*df x
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (a-x)*(f x)^2) (f' := P)
    (fun x _ => by
      convert ((hasDerivAt_const x a).sub (hasDerivAt_id x)).mul ((hd x).pow 2) using 1 <;>
        simp [P] <;> ring) (hP.intervalIntegrable 0 a)
  have hU : (∫ x in (0:ℝ)..a, -P x) ≤
      ∫ x in (0:ℝ)..a,(f x)^2+2*a*|f x*df x| := by
    apply intervalIntegral.integral_mono_on ha.le
    · exact hP.neg.intervalIntegrable _ _
    · exact ((hc.pow 2).add ((continuous_const.mul (hc.mul hdc).abs : Continuous (fun x => (2*a)*|f x*df x|)))).intervalIntegrable _ _
    · intro x hx
      have hax : 0≤a-x := sub_nonneg.mpr hx.2
      have hx0 : 0≤x := hx.1
      have H := mul_le_mul_of_nonneg_left (neg_le_abs (f x*df x)) (show 0≤2*(a-x) by positivity)
      have H' := mul_le_mul_of_nonneg_right (show 2*(a-x)≤2*a by linarith) (abs_nonneg (f x*df x))
      dsimp [P]
      nlinarith
  rw [intervalIntegral.integral_neg, hI] at hU
  rw [intervalIntegral.integral_add ((hc.pow 2).intervalIntegrable _ _)
    (((continuous_const.mul (hc.mul hdc).abs : Continuous (fun x => (2*a)*|f x*df x|))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hU
  simpa using hU

theorem actual_interval_trace_right {a : ℝ} (ha : 0<a) (f df : ℝ→ℝ)
    (hc : Continuous f) (hdc : Continuous df)
    (hd : ∀ x, HasDerivAt f (df x) x) :
    a*(f a)^2 ≤ (∫ x in (0:ℝ)..a,(f x)^2) +
      2*a*(∫ x in (0:ℝ)..a,|f x*df x|) := by
  let P : ℝ→ℝ := fun x => (f x)^2+2*x*f x*df x
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => x*(f x)^2) (f' := P)
    (fun x _ => by
      convert (hasDerivAt_id x).mul ((hd x).pow 2) using 1 <;>
        simp [P] <;> ring) (hP.intervalIntegrable 0 a)
  have hU : (∫ x in (0:ℝ)..a, P x) ≤
      ∫ x in (0:ℝ)..a,(f x)^2+2*a*|f x*df x| := by
    apply intervalIntegral.integral_mono_on ha.le
    · exact hP.intervalIntegrable _ _
    · exact ((hc.pow 2).add ((continuous_const.mul (hc.mul hdc).abs : Continuous (fun x => (2*a)*|f x*df x|)))).intervalIntegrable _ _
    · intro x hx
      have H := mul_le_mul_of_nonneg_left (le_abs_self (f x*df x)) (show 0≤2*x by linarith [hx.1])
      have H' := mul_le_mul_of_nonneg_right (show 2*x≤2*a by linarith [hx.2]) (abs_nonneg (f x*df x))
      dsimp [P]
      nlinarith
  rw [hI, intervalIntegral.integral_add ((hc.pow 2).intervalIntegrable _ _)
    (((continuous_const.mul (hc.mul hdc).abs : Continuous (fun x => (2*a)*|f x*df x|))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at hU
  simpa using hU
#print axioms actual_interval_trace_left
#print axioms actual_interval_trace_right
end EndoConnected
