import RobinCapsuleFieldResidual
import RobinCapsuleNormalAE
import RobinLocalGraphCompact
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1700000
def capUnitBall (d:ℕ):CenteredRegion (d+1):=⟨ballRegion 0 1 zero_lt_one,0,mem_ball_self zero_lt_one⟩
theorem cap_unit_ball_normal (d:ℕ):
    ∀ᵐ z ∂surfaceMeasure (capUnitBall d),outwardCovector (capUnitBall d).region 0 z=innerSL ℝ z ∧ ‖z‖=1 := by
  let K:=capUnitBall d
  have hS:=surface_covector_supports_all K.region K.inside
  have hN:=surface_covector_norm_one K.region K.inside
  filter_upwards [hS,hN,radial_surface_supported K] with z hs hn hz
  have hz':‖z‖=1:=by
    change z∈frontier (ball (0:Point (d+1)) 1) at hz
    rw [frontier,closure_ball _ (by norm_num:(1:ℝ)≠0),isOpen_ball.interior_eq] at hz
    exact le_antisymm (by simpa [mem_closedBall,dist_zero_right] using hz.1) (by simpa [mem_ball,dist_zero_right,not_lt] using hz.2)
  have H:=supporting_ball_normal _ hn 0 z zero_lt_one (by simpa using hz') (fun y hy=>hs y (by
    change y∈closure (ball (0:Point (d+1)) 1)
    rwa [closure_ball 0 (by norm_num:(1:ℝ)≠0)]))
  simpa using And.intro H hz'
theorem cap_unit_radial_sq (d:ℕ) (z:Point (d+1)):
    capRadialSq Finset.univ 1 z=‖z‖^2:=by simp [capRadialSq,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
theorem cap_unit_ball_boundary (d:ℕ) (η:ℝ):
    ∀ᵐ z ∂surfaceMeasure (capUnitBall d),η+∑ i:Fin (d+1),outwardCovector (capUnitBall d).region 0 z (EuclideanSpace.single i 1)*capDrift Finset.univ 1 η i z=0 := by
  filter_upwards [cap_unit_ball_normal d] with z hz
  rw [hz.1]
  have He (i:Fin (d+1)):(innerSL ℝ z) (EuclideanSpace.single i 1)=z i:=by
    change ⟪z,EuclideanSpace.single i (1:ℝ)⟫_ℝ=_
    simp [EuclideanSpace.inner_single_right]
  simp_rw [He,capDrift,Finset.mem_univ,if_true,cap_unit_radial_sq,hz.2,one_pow]
  unfold capsuleLogCoeff
  simp only [sub_self,mul_zero,zero_div,add_zero,one_pow,div_one]
  have H:(∑ i:Fin (d+1),z i*(-η*z i))=-η*‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.norm_eq_abs,sq_abs]
    ring
  rw [H,hz.2];ring
#print axioms cap_unit_ball_normal
#print axioms cap_unit_ball_boundary
end RobinFull
