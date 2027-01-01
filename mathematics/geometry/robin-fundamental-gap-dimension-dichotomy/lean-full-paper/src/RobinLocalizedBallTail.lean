import RobinTruncatedMassNorm
import RobinBoundedThinExtraction
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1400000
theorem localized_ball_tail (K:DiameterAlignedBody) {β E C:ℝ} (hβ:0<β)
    (u:H1 (alignedRobinRegion K)) (hu:WeakRobinEigen (alignedRobinCentered K) β E u)
    (hm:‖H1Mass (alignedRobinRegion K) u‖=1)
    (hE:(alignedLocalizationRadius K β)^2*(E-alignedThreshold K β)≤C)
    (c:Point 2) (hc:‖c‖≤1) {R:ℝ} (hR:3≤R) :
    let D:=localizedRegion K β hβ
    let U:=localizedLift K β hβ u
    (∫ z in (ball c (R+2))ᶜ,(H1Mass D U z)^2 ∂BulkMeasure D.carrier)≤16*C/R := by
  dsimp only
  let D:=localizedRegion K β hβ
  let U:=localizedLift K β hβ u
  have hB:∀ᵐ z ∂BulkMeasure D.carrier,z∈(ball c (R+2))ᶜ→z∈{z:Point 2|R≤|euclideanX z|} := by
    filter_upwards [ae_restrict_mem D.open_carrier.measurableSet] with z hz hC
    have hY: |euclideanY z|≤1:=(localized_region_box K hβ hz).2
    have he:‖z‖^2=(euclideanX z)^2+(euclideanY z)^2:=by
      conv_lhs=>rw [←planeCart_reconstruct z]
      exact planar_cart_norm_sq _ _
    have hNorm:‖z‖≤|euclideanX z|+1:=by
      apply le_of_sq_le_sq _ (by positivity)
      have H:=pow_le_pow_left₀ (abs_nonneg _) hY 2
      rw [sq_abs] at H
      rw [he]
      nlinarith [abs_nonneg (euclideanX z),sq_abs (euclideanX z)]
    have hDist:dist z c≤|euclideanX z|+2:=by
      rw [dist_eq_norm]
      exact (norm_sub_le z c).trans (by linarith)
    have hN:R+2≤dist z c:=le_of_not_gt (by simpa only [mem_compl_iff,mem_ball] using hC)
    change R≤|euclideanX z|
    linarith
  have hF:Integrable (fun z=>(H1Mass D U z)^2) (BulkMeasure D.carrier):=(Lp.memLp (H1Mass D U)).integrable_sq
  have hS:MeasurableSet {z:Point 2|R≤ |euclideanX z|}:=measurableSet_le measurable_const (continuous_abs.comp euclideanX_lipschitz.continuous).measurable
  rw [←integral_indicator isOpen_ball.measurableSet.compl]
  have H:=integral_mono_ae (hF.indicator isOpen_ball.measurableSet.compl) (hF.indicator hS)
    (show ∀ᵐ z ∂BulkMeasure D.carrier,(ball c (R+2))ᶜ.indicator (fun z=>(H1Mass D U z)^2) z≤
      {z:Point 2|R≤ |euclideanX z|}.indicator (fun z=>(H1Mass D U z)^2) z from by
      filter_upwards [hB] with z hz
      by_cases hZ:z∈(ball c (R+2))ᶜ
      · rw [indicator_of_mem hZ,indicator_of_mem (show z∈{z:Point 2|R≤|euclideanX z|} from hz hZ)]
      · rw [indicator_of_notMem hZ];exact indicator_nonneg (fun _ _=>sq_nonneg _) _)
  rw [integral_indicator hS] at H
  exact H.trans (localized_lift_tail_mass K hβ u hu hm hE hR)
#print axioms localized_ball_tail
end RobinFull
