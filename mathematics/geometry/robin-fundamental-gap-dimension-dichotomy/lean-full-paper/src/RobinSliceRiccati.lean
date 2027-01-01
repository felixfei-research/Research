import RobinIntervalMain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval
namespace RobinFull
set_option maxHeartbeats 750000
def sliceRobinForm (a b β : ℝ) (f : ℝ→ℝ) : ℝ :=
  (∫ x in a..b,(deriv f x)^2)+β*((f a)^2+(f b)^2)
def sliceMass (a b : ℝ) (f : ℝ→ℝ) : ℝ := ∫ x in a..b,(f x)^2
theorem slice_riccati_lower {a b lam : ℝ} (hab : a≤b) (f r : ℝ→ℝ)
    (hf : ContDiff ℝ 1 f) (hr : ContinuousOn r (Icc a b))
    (hrd : ∀ x∈Icc a b,HasDerivAt r (-lam-(r x)^2) x) :
    lam*sliceMass a b f + r b*(f b)^2-r a*(f a)^2 ≤ ∫ x in a..b,(deriv f x)^2 := by
  let A:=fun x=>(deriv f x-r x*f x)^2
  let B:=fun x=>(-lam-(r x)^2)*(f x)^2+r x*(2*f x*deriv f x)
  have hF x : HasDerivAt f (deriv f x) x := (hf.differentiable (by norm_num) x).hasDerivAt
  have hR x (hx : x∈Icc a b) : HasDerivAt (fun y=>r y*(f y)^2) (B x) x := by
    convert (hrd x hx).mul ((hF x).pow 2) using 1 <;> simp [B] <;> ring
  have hf' := hf.continuous_deriv (by norm_num)
  have hA : ContinuousOn A (Icc a b):=(hf'.continuousOn.sub (hr.mul hf.continuous.continuousOn)).pow 2
  have hB : ContinuousOn B (Icc a b) :=
    ((continuousOn_const.sub (hr.pow 2)).mul (hf.continuous.continuousOn.pow 2)).add
      (hr.mul ((continuousOn_const.mul hf.continuous.continuousOn).mul hf'.continuousOn))
  have hAint : IntervalIntegrable A volume a b := hA.intervalIntegrable_of_Icc hab
  have hBint : IntervalIntegrable B volume a b := hB.intervalIntegrable_of_Icc hab
  have hi : (∫ x in a..b,B x)=r b*(f b)^2-r a*(f a)^2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · simpa [uIcc_of_le hab] using (fun x hx=>hR x hx)
    · exact hBint
  have hEq : (fun x=>A x+B x)=(fun x=>(deriv f x)^2-lam*(f x)^2) := by
    funext x
    unfold A B
    ring
  have ha : 0≤∫ x in a..b,A x := intervalIntegral.integral_nonneg hab (fun x _=>sq_nonneg _)
  have H:=intervalIntegral.integral_add hAint hBint
  rw [hEq,intervalIntegral.integral_sub ((hf'.pow 2).intervalIntegrable a b) ((continuous_const.mul (hf.continuous.pow 2)).intervalIntegrable a b),
    intervalIntegral.integral_const_mul,hi] at H
  unfold sliceMass
  linarith
#print axioms slice_riccati_lower
end RobinFull
