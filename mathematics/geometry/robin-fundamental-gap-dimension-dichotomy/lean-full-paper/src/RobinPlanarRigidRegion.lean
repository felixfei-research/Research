import RobinScalePhysicalEigenvalue
import SteklovAffineMeasure
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Pointwise
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 850000
def robinRigidHomeo (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) : Point 2≃ₜ Point 2 :=
  U.toHomeomorph.trans (IsometryEquiv.addRight b).toHomeomorph
theorem robin_rigid_apply (U : Point 2≃ₗᵢ[ℝ]Point 2) (b z : Point 2) :
    robinRigidHomeo U b z=U z+b := rfl
theorem robin_rigid_symm_apply (U : Point 2≃ₗᵢ[ℝ]Point 2) (b z : Point 2) :
    (robinRigidHomeo U b).symm z=U.symm (z-b) := rfl
theorem robin_rigid_isometry (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) : Isometry (robinRigidHomeo U b) :=
  (IsometryEquiv.addRight b).isometry.comp U.isometry
def rigidRegion (K : Region 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) : Region 2 where
  carrier := (robinRigidHomeo U b) ⁻¹' K.carrier
  open_carrier := K.open_carrier.preimage (robinRigidHomeo U b).continuous
  bounded := by
    exact ((robinRigidHomeo U b).isCompact_preimage.2 K.compactClosure).isBounded.subset (preimage_mono subset_closure)
  convex := by
    intro x hx y hy s t hs ht hst
    have H : robinRigidHomeo U b (s•x+t•y)=s•robinRigidHomeo U b x+t•robinRigidHomeo U b y := by
      simp only [robin_rigid_apply,map_add,map_smul,smul_add]
      calc
        s•U x+t•U y+b=s•U x+t•U y+(s+t)•b := by rw [hst,one_smul]
        _ = _ := by rw [add_smul]; abel
    change robinRigidHomeo U b (s•x+t•y)∈K.carrier
    rw [H]
    exact K.convex hx hy hs ht hst
  nonempty := by
    obtain ⟨x,hx⟩:=K.nonempty
    exact ⟨(robinRigidHomeo U b).symm x,by change robinRigidHomeo U b ((robinRigidHomeo U b).symm x)∈K.carrier; rwa [Homeomorph.apply_symm_apply]⟩
def rigidCentered (K : CenteredRegion 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) : CenteredRegion 2 :=
  ⟨rigidRegion K.region U b,(robinRigidHomeo U b).symm K.center,by
    change robinRigidHomeo U b ((robinRigidHomeo U b).symm K.center)∈K.region.carrier
    rw [Homeomorph.apply_symm_apply]
    exact K.inside⟩
theorem robin_rigid_volume (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) :
    MeasurePreserving (robinRigidHomeo U b) volume volume :=
  (measurePreserving_add_right volume b).comp U.measurePreserving
theorem robin_rigid_bulk (K : Region 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) :
    MeasurePreserving (robinRigidHomeo U b) (BulkMeasure (rigidRegion K U b).carrier) (BulkMeasure K.carrier) :=
  (robin_rigid_volume U b).restrict_preimage K.open_carrier.measurableSet
#print axioms robin_rigid_isometry
#print axioms rigidRegion
#print axioms rigidCentered
#print axioms robin_rigid_bulk
end RobinFull
