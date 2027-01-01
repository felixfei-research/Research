import RobinCapsuleBoundary
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped Topology Pointwise NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1600000
def capPhysicalHeight {d:ℕ} (ε:ℝ) (y:CrossSection d):ℝ:=sqrt (ε^2-‖y‖^2)
def capAxialEnd {d:ℕ} (D ε:ℝ) (y:CrossSection d):ℝ:=D/2-ε+capPhysicalHeight ε y
theorem cap_physical_height_pos {d:ℕ} {ε:ℝ} (hε:0<ε) {y:CrossSection d} (hy:y∈ball 0 ε):
    0<capPhysicalHeight ε y:=by
  have H:‖y‖<ε:=by simpa [mem_ball,dist_zero_right] using hy
  exact sqrt_pos.2 (by nlinarith [norm_nonneg y])
theorem cap_physical_height_le {d:ℕ} {ε:ℝ} (hε:0<ε) (y:CrossSection d):
    capPhysicalHeight ε y≤ε:=by unfold capPhysicalHeight;exact (sqrt_le_iff).2 ⟨hε.le,by nlinarith⟩
theorem cap_axial_end_pos {d:ℕ} {D ε:ℝ} (hD:ε<D/2) (y:CrossSection d):0<capAxialEnd D ε y:=by unfold capAxialEnd capPhysicalHeight;linarith [sqrt_nonneg (ε^2-‖y‖^2)]
theorem cap_axial_slice_mem (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (x:ℝ) (y:CrossSection d):
    (splitCoordinates d).symm (x,y)∈actualCapsule d D ε ↔ y∈ball 0 ε ∧ x∈Ioo (-capAxialEnd D ε y) (capAxialEnd D ε y) := by
  rw [capsule_mem_squared d hε hD.le]
  have H1:capsuleAxial d ((splitCoordinates d).symm (x,y))=x:=by unfold capsuleAxial;rw [MeasurableEquiv.apply_symm_apply]
  have H2:capsuleCross d ((splitCoordinates d).symm (x,y))=y:=by unfold capsuleCross;rw [MeasurableEquiv.apply_symm_apply]
  rw [H1,H2]
  constructor
  · intro H
    have hy:‖y‖<ε:=by nlinarith [norm_nonneg y,sq_nonneg (capsuleAxialExcess D ε x)]
    have hp:0<capPhysicalHeight ε y:=cap_physical_height_pos hε (by simpa [mem_ball,dist_zero_right] using hy)
    have he: capsuleAxialExcess D ε x<capPhysicalHeight ε y:=(lt_sqrt (le_max_left _ _)).mpr (by unfold capsuleAxialExcess at H;linarith)
    have hx:|x|<capAxialEnd D ε y:=by
      unfold capAxialEnd capsuleAxialExcess at *
      have H':=le_max_right 0 (|x|-(D/2-ε))
      linarith
    exact ⟨by simpa [mem_ball,dist_zero_right] using hy,abs_lt.mp hx⟩
  · rintro ⟨hy,hx⟩
    have hp:=cap_physical_height_pos hε hy
    have hX:=abs_lt.mpr hx
    have H: capsuleAxialExcess D ε x<capPhysicalHeight ε y:=by
      unfold capsuleAxialExcess
      apply max_lt hp
      unfold capAxialEnd at hX
      linarith
    have H':=(lt_sqrt (le_max_left _ _)).mp H
    unfold capPhysicalHeight at H'
    unfold capsuleAxialExcess
    linarith
theorem cap_physical_height_scale (d:ℕ) {ε:ℝ} (hε:0<ε) (y:CrossSection d):
    capPhysicalHeight ε (ε•y)=ε*halfHeight y:=by
  unfold capPhysicalHeight halfHeight
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε,mul_pow,show ε^2-ε^2*‖y‖^2=ε^2*(1-‖y‖^2) by ring]
  rw [Real.sqrt_mul (sq_nonneg ε),Real.sqrt_sq hε.le]
#print axioms cap_axial_slice_mem
#print axioms cap_physical_height_scale
end RobinFull
