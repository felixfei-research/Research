import RobinSliceEvenGround
import RobinSliceAlgebra
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval ContDiff
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 900000
def sliceCosMode (a β : ℝ) (x : ℝ) : ℝ := cos ((evenRoot (a*β)/a)*x)
theorem slice_cos_mode_smooth (a β : ℝ) : ContDiff ℝ ∞ (sliceCosMode a β) := by
  unfold sliceCosMode
  fun_prop
theorem slice_cos_mode_weak {a β : ℝ} (ha : 0<a) (hβ : 0≤β) (f : ℝ→ℝ) (hf : ContDiff ℝ 1 f) :
    sliceBilinear (-a) a β f (sliceCosMode a β)=
      (evenRoot (a*β)/a)^2*sliceInner (-a) a f (sliceCosMode a β) := by
  let k:=evenRoot (a*β)/a
  let g:=sliceCosMode a β
  obtain ⟨hr,hEq⟩:=evenRoot_nonneg_spec (mul_nonneg ha.le hβ)
  have hk : 0≤k:=div_nonneg hr.1 ha.le
  have hka : k*a=evenRoot (a*β):=div_mul_cancel₀ _ ha.ne'
  have hga : 0<cos (k*a) := by
    rw [hka]
    exact cos_pos_of_mem_Ioo ⟨by linarith [hr.1,Real.pi_pos],hr.2⟩
  let gp:=fun x=> -k*sin (k*x)
  have hg x : HasDerivAt g (gp x) x := by
    have H : HasDerivAt (fun t : ℝ=>k*t) k x := by simpa using (hasDerivAt_id x).const_mul k
    convert H.cos using 1
    ring
  have hgp x : HasDerivAt gp (-(k^2)*g x) x := by
    have H : HasDerivAt (fun t : ℝ=>k*t) k x := by simpa using (hasDerivAt_id x).const_mul k
    convert H.sin.const_mul (-k) using 1
    change -k^2*cos (k*x)=_
    ring
  have hDg : deriv g=gp:=funext fun x=>(hg x).deriv
  have hEnd : gp a= -β*g a := by
    change -k*sin (k*a)= -β*cos (k*a)
    rw [hka]
    change evenRoot (a*β)*tan (evenRoot (a*β))=a*β at hEq
    rw [tan_eq_sin_div_cos] at hEq
    have hc : cos (evenRoot (a*β))≠0 := by rw [←hka]; exact hga.ne'
    field_simp at hEq
    unfold k
    field_simp
    linarith
  have hStart : gp (-a)=β*g (-a) := by
    change -k*sin (k*(-a))=β*cos (k*(-a))
    rw [mul_neg,sin_neg,cos_neg]
    change -k*sin (k*a)= -β*cos (k*a) at hEnd
    linarith
  let F:=fun x=>f x*gp x
  let G:=fun x=>deriv f x*gp x+f x*(-(k^2)*g x)
  have hF x : HasDerivAt F (G x) x :=
    ((hf.differentiable (by norm_num) x).hasDerivAt).mul (hgp x)
  have hCg : Continuous g:=(slice_cos_mode_smooth a β).continuous
  have hCgp : Continuous gp:=by unfold gp; fun_prop
  have hG : Continuous G := (hf.continuous_deriv (by norm_num)).mul hCgp |>.add
    (hf.continuous.mul (continuous_const.mul hCg))
  have H : (∫ x in -a..a,G x)= F a-F (-a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hF x) (hG.intervalIntegrable _ _)
  unfold F at H
  rw [hEnd,hStart] at H
  have hGi : IntervalIntegrable (fun x=>deriv f x*gp x) volume (-a) a :=
    ((hf.continuous_deriv (by norm_num)).mul hCgp).intervalIntegrable _ _
  have hGj : IntervalIntegrable (fun x=>f x*(-(k^2)*g x)) volume (-a) a :=
    (hf.continuous.mul (continuous_const.mul hCg)).intervalIntegrable _ _
  unfold G at H
  rw [intervalIntegral.integral_add hGi hGj] at H
  have hEqI : (∫ x in -a..a,f x*(-(k^2)*g x))=-(k^2)*(∫ x in -a..a,f x*g x) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    ring
  rw [hEqI] at H
  change sliceBilinear (-a) a β f g=k^2*sliceInner (-a) a f g
  unfold sliceBilinear sliceInner
  rw [hDg]
  linarith
#print axioms slice_cos_mode_smooth
#print axioms slice_cos_mode_weak
end RobinFull
