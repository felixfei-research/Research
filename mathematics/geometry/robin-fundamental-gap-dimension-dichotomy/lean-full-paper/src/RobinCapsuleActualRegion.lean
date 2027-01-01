import RobinCapsulePhysical
import RobinLocalGraphCompact
import RobinPhysicalCenterIndependent
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology Pointwise NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 1500000
theorem capsule_convex (d:ℕ) (D ε:ℝ):Convex ℝ (actualCapsule d D ε) := by
  unfold actualCapsule
  let A:ℝ→ₗ[ℝ]Ambient d:={
    toFun:=onAxis d
    map_add':=axis_add d
    map_smul':=by intro c x;ext i;simp [onAxis,EuclideanSpace.single_apply] }
  have hA:(A:ℝ→Ambient d)=onAxis d:=rfl
  rw [←hA]
  exact ((convex_Icc _ _).linear_image A).add (convex_ball _ _)
theorem capsule_open (d:ℕ) (D ε:ℝ):IsOpen (actualCapsule d D ε):=by
  unfold actualCapsule
  exact isOpen_ball.add_left
theorem capsule_center_mem (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2):0∈actualCapsule d D ε:=by
  refine ⟨onAxis d 0,⟨0,⟨by linarith,by linarith⟩,rfl⟩,0,mem_ball_self hε,?_⟩
  simp [onAxis]
def capsuleActualRegion (d:ℕ) (D ε:ℝ) (hε:0<ε) (hD:ε<D/2):Region (d+2):=
  ⟨actualCapsule d D ε,capsule_open d D ε,Metric.isBounded_iff.mpr ⟨D,fun x hx y hy=>capsule_dist_bound d hε hx hy⟩,
    capsule_convex d D ε,⟨0,capsule_center_mem d hε hD⟩⟩
def capsuleActualCentered (d:ℕ) (D ε:ℝ) (hε:0<ε) (hD:ε<D/2):CenteredRegion (d+2):=
  ⟨capsuleActualRegion d D ε hε hD,0,capsule_center_mem d hε hD⟩
theorem capsule_actual_diameter (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2):Metric.diam (capsuleActualRegion d D ε hε hD).carrier=D:=actual_capsule_fixed_diameter d hε hD.le
#print axioms capsule_convex
#print axioms capsule_actual_diameter
end RobinFull
