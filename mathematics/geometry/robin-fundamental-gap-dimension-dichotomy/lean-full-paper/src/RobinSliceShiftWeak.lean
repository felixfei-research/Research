import RobinSliceShiftLower
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology Interval ContDiff
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1000000
theorem slice_shift_mode_weak {l r β:ℝ} (h:l<r) (hβ:0≤β) (f:ℝ→ℝ) (hf:ContDiff ℝ 1 f) :
    sliceBilinear l r β f (sliceShiftMode l r β)=sliceGroundEnergy l r β*sliceInner l r f (sliceShiftMode l r β) := by
  let a:=sliceHalfWidth l r
  let c:=sliceCenter l r
  let F (t:ℝ):=f (t+c)
  have ha:0<a:=by unfold a sliceHalfWidth;linarith
  have hF:ContDiff ℝ 1 F:=hf.comp (contDiff_id.add contDiff_const)
  let G:=sliceShiftMode l r β
  have hG:ContDiff ℝ 1 G:=(slice_shift_mode_smooth l r β).of_le (by norm_num)
  have hEq: (fun t=>G (t+c))=sliceCosMode a β:=by
    funext t;change sliceCosMode a β (t+c-c)=_;rw [add_sub_cancel_right]
  have hD (g:ℝ→ℝ) (hg:ContDiff ℝ 1 g) (t:ℝ):
      deriv (fun s=>g (s+c)) t=deriv g (t+c):=by
    simpa using (((hg.differentiable (by norm_num) _).hasDerivAt.comp t ((hasDerivAt_id t).add_const c)).deriv)
  have H:=slice_cos_mode_weak ha hβ F hF
  rw [←hEq,show F=(fun t=>f (t+c)) from rfl] at H
  unfold sliceBilinear sliceInner at H
  simp_rw [hD f hf,hD G hG] at H
  have h1:-a+c=l:=by dsimp [a,c,sliceHalfWidth,sliceCenter];ring
  have h2:a+c=r:=by dsimp [a,c,sliceHalfWidth,sliceCenter];ring
  rw [intervalIntegral.integral_comp_add_right (fun x=>deriv f x*deriv G x) c,
    intervalIntegral.integral_comp_add_right (fun x=>f x*G x) c,h1,h2] at H
  unfold sliceBilinear sliceInner sliceGroundEnergy
  exact H
#print axioms slice_shift_mode_weak
end RobinFull
