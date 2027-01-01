import RobinCapsuleNormalizedBulk
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1400000
def capAxialChart {d:ℕ} (y:CrossSection d) (x:ℝ):Ambient d:=(splitCoordinates d).symm (x,y)
theorem cap_axial_chart_apply {d:ℕ} (y:CrossSection d) (x:ℝ):
    capAxialChart y x=x•EuclideanSpace.single 0 (1:ℝ)+capAxialChart y 0 := by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i
  · have h1:capsuleAxial d (capAxialChart y x)=x:=by unfold capAxialChart capsuleAxial;rw [MeasurableEquiv.apply_symm_apply]
    have h0:capsuleAxial d (capAxialChart y 0)=0:=by unfold capAxialChart capsuleAxial;rw [MeasurableEquiv.apply_symm_apply]
    rw [capsule_axial_apply] at h1 h0
    simp [h1,h0]
  · have h1:capsuleCross d (capAxialChart y x)=y:=by unfold capAxialChart capsuleCross;rw [MeasurableEquiv.apply_symm_apply]
    have h0:capsuleCross d (capAxialChart y 0)=y:=by unfold capAxialChart capsuleCross;rw [MeasurableEquiv.apply_symm_apply]
    have H:(capAxialChart y x) j.succ=(capAxialChart y 0) j.succ:=by
      simpa only [capsule_cross_apply] using congrArg (fun z:CrossSection d=>z j) (h1.trans h0.symm)
    rw [H]
    simp [EuclideanSpace.single_apply]
theorem cap_axial_chart_smooth {d:ℕ} (y:CrossSection d):ContDiff ℝ ∞ (capAxialChart y):=by
  rw [show capAxialChart y=(fun x:ℝ=>x•EuclideanSpace.single 0 (1:ℝ)+capAxialChart y 0) from funext (cap_axial_chart_apply y)]
  fun_prop
theorem cap_axial_chart_lineDeriv {d:ℕ} (y:CrossSection d) (f:Ambient d→ℝ) (x:ℝ):
    lineDeriv ℝ f (capAxialChart y x) (EuclideanSpace.single 0 1)=deriv (fun t=>f (capAxialChart y t)) x := by
  unfold lineDeriv
  have H:(fun t:ℝ=>f (capAxialChart y x+t•EuclideanSpace.single 0 1))=(fun t=>f (capAxialChart y (t+x))):=by
    funext t
    rw [cap_axial_chart_apply y x,cap_axial_chart_apply y (t+x),add_smul]
    congr 1
    abel
  rw [H]
  exact (deriv_comp_add_const (fun t=>f (capAxialChart y t)) x 0).trans (by rw [zero_add])
theorem cap_axial_chart_deriv {d:ℕ} (y:CrossSection d) {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f) (x:ℝ):
    deriv (fun t=>f (capAxialChart y t)) x=bulkPartial 0 f (capAxialChart y x):=by
  rw [←cap_axial_chart_lineDeriv y f x,(hf.differentiable (by simp) _).lineDeriv_eq_fderiv];rfl
#print axioms cap_axial_chart_apply
#print axioms cap_axial_chart_lineDeriv
#print axioms cap_axial_chart_deriv
end RobinFull
