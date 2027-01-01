import RobinBoundedThinExtraction
import RobinPhysicalEigenPair
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
def boundedThinLift (K : DiameterAlignedBody) (u : H1 (alignedRobinRegion K)) : H1 (boundedThinRegion K) :=
  anisotropicNormalizedH1 (alignedRobinRegion K) 0 1 (alignedThickness K) zero_lt_one (aligned_thickness_spec K).2.1 u
theorem bounded_thin_lift_mass (K : DiameterAlignedBody) (u : H1 (alignedRobinRegion K)) :
    ‖H1Mass (boundedThinRegion K) (boundedThinLift K u)‖^2=‖H1Mass (alignedRobinRegion K) u‖^2 :=
  anisotropic_normalized_mass_sq _ _ _ _ _ _ _
theorem bounded_thin_lift_inner (K : DiameterAlignedBody) (u v : H1 (alignedRobinRegion K)) :
    ⟪H1Mass (boundedThinRegion K) (boundedThinLift K u),H1Mass (boundedThinRegion K) (boundedThinLift K v)⟫_ℝ=
      ⟪H1Mass (alignedRobinRegion K) u,H1Mass (alignedRobinRegion K) v⟫_ℝ :=
  anisotropic_normalized_inner _ _ _ _ _ _ _ _
theorem bounded_thin_lift_partial (K : DiameterAlignedBody) (u : H1 (alignedRobinRegion K)) :
    ‖partialMap (boundedThinRegion K).carrier 0 (boundedThinLift K u).val‖^2=
      ‖partialMap (alignedRobinRegion K).carrier 0 u.val‖^2 ∧
    ‖partialMap (boundedThinRegion K).carrier 1 (boundedThinLift K u).val‖^2=
      (alignedThickness K)^2*‖partialMap (alignedRobinRegion K).carrier 1 u.val‖^2 := by
  constructor
  · have H:=anisotropic_normalized_partial_sq (alignedRobinRegion K) 0 1 (alignedThickness K) zero_lt_one
        (aligned_thickness_spec K).2.1 u (0:Fin 2)
    simpa [boundedThinLift,boundedThinRegion,anisotropicFactor] using H
  · have H:=anisotropic_normalized_partial_sq (alignedRobinRegion K) 0 1 (alignedThickness K) zero_lt_one
        (aligned_thickness_spec K).2.1 u (1:Fin 2)
    simpa [boundedThinLift,boundedThinRegion,anisotropicFactor] using H
theorem bounded_thin_lift_energy (K : DiameterAlignedBody) {β E C : ℝ} (hβ : 0≤β)
    {u : H1 (alignedRobinRegion K)} (hu : WeakRobinEigen (alignedRobinCentered K) β E u)
    (hM : ‖H1Mass (alignedRobinRegion K) u‖=1) (hC : E≤C) :
    ‖boundedThinLift K u‖^2≤1+C ∧
      ‖partialMap (boundedThinRegion K).carrier 1 (boundedThinLift K u).val‖^2≤
        (alignedThickness K)^2*C := by
  let J:=alignedRobinRegion K
  let A:=boundedThinRegion K
  have hQ:=weak_robin_eigen_Q (alignedRobinCentered K) hu
  change ‖H1Mass J u‖=1 at hM

  change robinActualQ (alignedRobinCentered K) β u=E*‖H1Mass J u‖^2 at hQ

  rw [hM,one_pow,mul_one] at hQ
  unfold robinActualQ at hQ
  rw [Fin.sum_univ_two] at hQ
  change ‖partialMap J.carrier 0 u.val‖^2+‖partialMap J.carrier 1 u.val‖^2+β*‖H1Trace (alignedRobinCentered K) u‖^2=E at hQ

  have hT : 0≤β*‖H1Trace (alignedRobinCentered K) u‖^2:=mul_nonneg hβ (sq_nonneg _)
  have H : ‖partialMap J.carrier 0 u.val‖^2+‖partialMap J.carrier 1 u.val‖^2≤C := by linarith
  have hP:=bounded_thin_lift_partial K u
  have hMass:=bounded_thin_lift_mass K u
  rw [hM,one_pow] at hMass
  have hNorm := bulk_graph_norm_sq A.carrier (boundedThinLift K u).val
  rw [Fin.sum_univ_two] at hNorm
  change ‖boundedThinLift K u‖^2=‖H1Mass A (boundedThinLift K u)‖^2+_ at hNorm
  rw [hMass,hP.1,hP.2] at hNorm
  have hTh := aligned_thickness_le_one K
  have hTh2 : (alignedThickness K)^2≤1 := by
    have T:=pow_le_pow_left₀ (aligned_thickness_spec K).2.1.le hTh 2
    simpa using T
  have hK : (alignedThickness K)^2*‖partialMap J.carrier 1 u.val‖^2≤‖partialMap J.carrier 1 u.val‖^2 :=
    mul_le_of_le_one_left (sq_nonneg _) hTh2
  constructor
  · linarith [hNorm,H,hK]
  · rw [hP.2]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ‖partialMap J.carrier 0 u.val‖]) (sq_nonneg _)
#print axioms bounded_thin_lift_mass
#print axioms bounded_thin_lift_inner
#print axioms bounded_thin_lift_partial
#print axioms bounded_thin_lift_energy
end RobinFull
