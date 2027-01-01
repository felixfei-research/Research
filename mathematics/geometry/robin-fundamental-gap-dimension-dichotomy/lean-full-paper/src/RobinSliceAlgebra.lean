import RobinSliceRiccati
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval
namespace RobinFull
set_option maxHeartbeats 850000
def sliceInner (a b : ℝ) (f g : ℝ→ℝ) : ℝ := ∫ x in a..b,f x*g x
def sliceBilinear (a b β : ℝ) (f g : ℝ→ℝ) : ℝ :=
  (∫ x in a..b,deriv f x*deriv g x)+β*(f a*g a+f b*g b)
theorem slice_inner_sub_smul (a b c : ℝ) {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) :
    sliceInner a b (fun x=>f x-c*g x) g=sliceInner a b f g-c*sliceMass a b g := by
  unfold sliceInner sliceMass
  simp_rw [show ∀ x:ℝ,(f x-c*g x)*g x=f x*g x-c*(g x)^2 from fun x=>by ring]
  rw [intervalIntegral.integral_sub ((hf.mul hg).intervalIntegrable a b)
    ((continuous_const.mul (hg.pow 2)).intervalIntegrable a b),intervalIntegral.integral_const_mul]
theorem slice_mass_sub_smul (a b c : ℝ) {f g : ℝ→ℝ} (hf : Continuous f) (hg : Continuous g) :
    sliceMass a b (fun x=>f x-c*g x)=sliceMass a b f-2*c*sliceInner a b f g+c^2*sliceMass a b g := by
  unfold sliceMass sliceInner
  simp_rw [show ∀ x:ℝ,(f x-c*g x)^2=(f x)^2-(2*c)*(f x*g x)+c^2*(g x)^2 from fun x=>by ring]
  have h1 : IntervalIntegrable (fun x=>(f x)^2) volume a b := (hf.pow 2).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun x=>(2*c)*(f x*g x)) volume a b := (continuous_const.mul (hf.mul hg)).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun x=>c^2*(g x)^2) volume a b := (continuous_const.mul (hg.pow 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_add (h1.sub h2) h3,intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
theorem slice_form_sub_smul (a b β c : ℝ) {f g : ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    sliceRobinForm a b β (fun x=>f x-c*g x)=sliceRobinForm a b β f-2*c*sliceBilinear a b β f g+c^2*sliceRobinForm a b β g := by
  have hder (x : ℝ) : deriv (fun x=>f x-c*g x) x=deriv f x-c*deriv g x := by
    exact (((hf.differentiable (by norm_num) x).hasDerivAt).sub ((hg.differentiable (by norm_num) x).hasDerivAt.const_mul c)).deriv
  have H:=slice_mass_sub_smul a b c (hf.continuous_deriv (by norm_num)) (hg.continuous_deriv (by norm_num))
  unfold sliceMass sliceInner at H
  unfold sliceRobinForm sliceBilinear
  simp_rw [hder]
  rw [H]
  ring
theorem slice_mass_nonneg {a b : ℝ} (hab : a≤b) (f : ℝ→ℝ) : 0≤sliceMass a b f :=
  intervalIntegral.integral_nonneg hab (fun _ _=>sq_nonneg _)
#print axioms slice_inner_sub_smul
#print axioms slice_mass_sub_smul
#print axioms slice_form_sub_smul
#print axioms slice_mass_nonneg
end RobinFull
