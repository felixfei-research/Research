import RobinBoundedThinAxialEquation
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1150000
theorem bounded_thin_eigen_energy_parts (K : DiameterAlignedBody) {β E M : ℝ} (hβ : 0≤β)
    {u : H1 (alignedRobinRegion K)} (hu : WeakRobinEigen (alignedRobinCentered K) β E u)
    (hm : ‖H1Mass (alignedRobinRegion K) u‖=1) (hE : E≤M) :
    ‖partialMap (alignedRobinRegion K).carrier 1 u.val‖≤Real.sqrt M ∧
      Real.sqrt β*‖H1Trace (alignedRobinCentered K) u‖≤Real.sqrt M := by
  have hQ:=weak_robin_eigen_Q (alignedRobinCentered K) hu
  change robinActualQ (alignedRobinCentered K) β u=E*‖H1Mass (alignedRobinRegion K) u‖^2 at hQ
  rw [hm,one_pow,mul_one] at hQ
  unfold robinActualQ at hQ
  rw [Fin.sum_univ_two] at hQ
  change ‖partialMap (alignedRobinRegion K).carrier 0 u.val‖^2+
    ‖partialMap (alignedRobinRegion K).carrier 1 u.val‖^2+β*‖H1Trace (alignedRobinCentered K) u‖^2=E at hQ
  have hV : ‖partialMap (alignedRobinRegion K).carrier 1 u.val‖^2≤M := by
    linarith [sq_nonneg ‖partialMap (alignedRobinRegion K).carrier 0 u.val‖,
      mul_nonneg hβ (sq_nonneg ‖H1Trace (alignedRobinCentered K) u‖)]
  have hM : 0≤M:=(sq_nonneg _).trans hV
  constructor
  · exact (Real.le_sqrt (norm_nonneg _) hM).mpr hV
  · apply (Real.le_sqrt (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hM).mpr
    rw [mul_pow,Real.sq_sqrt hβ]
    linarith [sq_nonneg ‖partialMap (alignedRobinRegion K).carrier 0 u.val‖,
      sq_nonneg ‖partialMap (alignedRobinRegion K).carrier 1 u.val‖]
theorem bounded_thin_residual_small (K : DiameterAlignedBody) {β E M B : ℝ} (hβ : 0≤β)
    {u : H1 (alignedRobinRegion K)} (hu : WeakRobinEigen (alignedRobinCentered K) β E u)
    (hm : ‖H1Mass (alignedRobinRegion K) u‖=1) (hE : E≤M) (hB : 0≤B) (hratio : β/alignedThickness K≤B)
    {g : ℝ→ℝ} (hg : Continuous g) {a C : ℝ} (ha : 0<a) (hC : 0≤C) (hb : ∀ x,|g x|≤C)
    (hs : ∀ x∉Ioo a (1-a),g x=0) :
    let e:=alignedThickness K
    |(β/Real.sqrt e)*((∫ z,alignedEndpointDerivCoeff K g z*partialMap (alignedRobinRegion K).carrier 1 u.val z ∂BulkMeasure (alignedRobinRegion K).carrier)+
       ∫ z,(1-|alignedNy K z|)*g (euclideanX z)*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K)|≤
      β*C*Real.sqrt M + (e/a)^2*Real.sqrt ((2*(1+1/a))*(∫ x in Ioo (0:ℝ) 1,g x^2))*Real.sqrt B*Real.sqrt M := by
  dsimp only
  let e:=alignedThickness K
  have he : 0<e:=(aligned_thickness_spec K).2.1
  have hParts:=bounded_thin_eigen_energy_parts K hβ hu hm hE
  have h1:=aligned_endpoint_deriv_pair_bound K u hg.measurable hC hb
  have h2:=aligned_trace_deficit_bound K (H1Trace (alignedRobinCentered K) u) hg ha hs
  let X:=∫ z,alignedEndpointDerivCoeff K g z*partialMap (alignedRobinRegion K).carrier 1 u.val z ∂BulkMeasure (alignedRobinRegion K).carrier
  let Y:=∫ z,(1-|alignedNy K z|)*g (euclideanX z)*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K
  let A:=Real.sqrt ((2*(1+1/a))*(∫ x in Ioo (0:ℝ) 1,g x^2))
  change |X|≤C*Real.sqrt e*‖partialMap (alignedRobinRegion K).carrier 1 u.val‖ at h1
  change |Y|≤(e/a)^2*A*‖H1Trace (alignedRobinCentered K) u‖ at h2
  change |(β/Real.sqrt e)*(X+Y)|≤β*C*Real.sqrt M+(e/a)^2*A*Real.sqrt B*Real.sqrt M
  have hP : 0≤β/Real.sqrt e:=div_nonneg hβ (Real.sqrt_nonneg _)
  rw [abs_mul,abs_of_nonneg hP]
  apply (mul_le_mul_of_nonneg_left (abs_add_le X Y) hP).trans
  rw [mul_add]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left h1 hP).trans
    have ht : (β/Real.sqrt e)*(C*Real.sqrt e*‖partialMap (alignedRobinRegion K).carrier 1 u.val‖)=β*C*‖partialMap (alignedRobinRegion K).carrier 1 u.val‖ := by
      field_simp [(Real.sqrt_pos.2 he).ne'] <;> ring
    rw [ht]
    exact mul_le_mul_of_nonneg_left hParts.1 (mul_nonneg hβ hC)
  · apply (mul_le_mul_of_nonneg_left h2 hP).trans
    have hR : Real.sqrt (β/e)≤Real.sqrt B:=Real.sqrt_le_sqrt hratio
    have hEq : β/Real.sqrt e=Real.sqrt (β/e)*Real.sqrt β := by
      rw [Real.sqrt_div hβ]
      field_simp [(Real.sqrt_pos.2 he).ne']
      nlinarith [Real.sq_sqrt hβ]
    rw [hEq]
    have hT : (Real.sqrt (β/e)*Real.sqrt β)*((e/a)^2*A*‖H1Trace (alignedRobinCentered K) u‖)=
        (e/a)^2*A*(Real.sqrt (β/e)*(Real.sqrt β*‖H1Trace (alignedRobinCentered K) u‖)) := by ring
    rw [hT,mul_assoc ((e/a)^2*A)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    exact mul_le_mul hR hParts.2 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)
#print axioms bounded_thin_eigen_energy_parts
#print axioms bounded_thin_residual_small
end RobinFull
