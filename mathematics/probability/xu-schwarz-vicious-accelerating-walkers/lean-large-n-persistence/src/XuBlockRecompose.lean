import XuMeasurableChart
open MeasureTheory Set
open scoped Interval
namespace XuLargeN

theorem exponential_convolution_split (a T t : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ s in (0:ℝ)..(T+t), Real.exp (-a*(T+t-s))*w s) =
      Real.exp (-a*t)*(∫ s in (0:ℝ)..T, Real.exp (-a*(T-s))*w s) +
      ∫ s in (0:ℝ)..t, Real.exp (-a*(t-s))*w (T+s) := by
  have hc : Continuous (fun s : ℝ => Real.exp (-a*(T+t-s))*w s) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 T) (hc.intervalIntegrable T (T+t))]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · have he := intervalIntegral.integral_comp_add_right
      (f := fun s : ℝ => Real.exp (-a*(T+t-s))*w s) T (a := 0) (b := t)
    rw [zero_add, add_comm t T] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only
    have e : T+t-(s+T) = t-s := by ring
    rw [e, add_comm s T]

theorem exponential_convolution_constant (a t c : ℝ) :
    a*(∫ s in (0:ℝ)..t, Real.exp (-a*(t-s))*c) = (1-Real.exp (-a*t))*c := by
  have hl (s : ℝ) : HasDerivAt (fun s : ℝ => -a*(t-s)) a s := by
    convert ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-a) using 1
    dsimp; ring
  have hD s : HasDerivAt (fun s : ℝ => Real.exp (-a*(t-s))*c)
      (a*(Real.exp (-a*(t-s))*c)) s := by
    convert (hl s).exp.mul_const c using 1
    ring
  have hc : Continuous (fun s : ℝ => a*(Real.exp (-a*(t-s))*c)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
    (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul,sub_self,mul_zero,Real.exp_zero,one_mul,sub_zero] at h
  rw [h]; ring

def restartTape (w : ℝ → ℝ) (T : ℝ) : ℝ → ℝ := fun s => w (T+s)-w T

theorem physicalVelocity_restart (δ b T t : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    physicalVelocity δ b w (T+t) =
      physicalVelocity δ (physicalVelocity δ b w T) (restartTape w T) t := by
  unfold physicalVelocity tubeVelocityError restartTape
  rw [exponential_convolution_split (δ/2) T t hw]
  have h₁ : Continuous (fun s : ℝ => Real.exp (-(δ/2)*(t-s))*w (T+s)) := by fun_prop
  have h₂ : Continuous (fun s : ℝ => Real.exp (-(δ/2)*(t-s))*w T) := by fun_prop
  have hsub (s : ℝ) : Real.exp (-(δ/2)*(t-s))*(w (T+s)-w T) =
      Real.exp (-(δ/2)*(t-s))*w (T+s)-Real.exp (-(δ/2)*(t-s))*w T := mul_sub ..
  simp_rw [hsub]
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable 0 t) (h₂.intervalIntegrable 0 t)]
  have he : Real.exp (-(δ/2)*(T+t)) = Real.exp (-(δ/2)*t)*Real.exp (-(δ/2)*T) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  have hc := exponential_convolution_constant (δ/2) t (w T)
  linear_combination -hc


theorem physicalVelocity_continuous (δ b : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (physicalVelocity δ b w) := by
  have h := tubeVelocityError_continuous (δ := δ) hw
  unfold physicalVelocity
  fun_prop

theorem physicalPosition_restart (δ a b T t : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    physicalPosition δ a b w (T+t) =
      physicalPosition δ (physicalPosition δ a b w T) (physicalVelocity δ b w T)
        (restartTape w T) t := by
  unfold physicalPosition
  rw [exponential_convolution_split (3*δ/2) T t (physicalVelocity_continuous δ b hw)]
  simp_rw [physicalVelocity_restart δ b T _ hw]
  have he : Real.exp (-(3*δ/2)*(T+t)) =
      Real.exp (-(3*δ/2)*t)*Real.exp (-(3*δ/2)*T) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  ring


theorem consecutive_good_iff_restart (δ : ℝ) (z : ℝ × ℝ) (T : ℝ) {w : ℝ → ℝ}
    (hw : Continuous w) :
    KineticBoxReturn (fun s => physicalPosition δ z.1 z.2 w (T+s))
        (fun s => physicalVelocity δ z.2 w (T+s)) ↔
    blockGood δ (physicalPosition δ z.1 z.2 w T, physicalVelocity δ z.2 w T)
        (restartTape w T) := by
  unfold blockGood
  simp_rw [physicalPosition_restart δ z.1 z.2 T _ hw,
    physicalVelocity_restart δ z.2 T _ hw]

end XuLargeN
