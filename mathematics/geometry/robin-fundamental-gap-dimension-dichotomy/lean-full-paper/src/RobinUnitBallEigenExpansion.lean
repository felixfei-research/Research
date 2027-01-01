import RobinUnitBallField
import RobinCapsuleWeightedTransform
import RobinSmoothDriftUncut
import RobinFirstRayleighActual
import RobinPhysicalEigenPair
import RobinQEigenAlgebra
noncomputable section
open Set Filter MeasureTheory Real Metric
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
set_option maxHeartbeats 2800000
theorem cap_unit_ball_smooth_form (d:ℕ) {η:ℝ}
    {f:Point (d+1)→ℝ} (hf:ContDiff ℝ 1 f):
    robinActualQ (capUnitBall d) η (H1SmoothValue (capUnitBall d).region f hf)=
      (∫ z,∑ i:Fin (d+1),(bulkPartial i f z-capDrift Finset.univ 1 η i z*f z)^2 ∂BulkMeasure (capUnitBall d).region.carrier)+
      (∫ z,capResidual Finset.univ 1 η z*f z^2 ∂BulkMeasure (capUnitBall d).region.carrier) := by
  rw [smooth_drift_uncut (capUnitBall d) (by omega) η hf (capDrift Finset.univ 1 η) (fun i=>(cap_drift_smooth Finset.univ 1 η i).of_le (by simp))]
  have h0:(∫ z,(η+∑ i:Fin (d+1),outwardCovector (capUnitBall d).region (capUnitBall d).center z (EuclideanSpace.single i 1)*capDrift Finset.univ 1 η i z)*f z^2 ∂surfaceMeasure (capUnitBall d))=0:=by
    rw [←integral_zero (Point (d+1)) ℝ]
    apply integral_congr_ae
    filter_upwards [cap_unit_ball_boundary d η] with z hz
    change (η+∑ i:Fin (d+1),outwardCovector (capUnitBall d).region 0 z (EuclideanSpace.single i 1)*capDrift Finset.univ 1 η i z)*f z^2=0
    rw [hz,zero_mul]
  rw [h0,add_zero]
  rfl
theorem cap_unit_ball_residual (d:ℕ) {η:ℝ} (hη:η∈Icc (0:ℝ) 1) {z:Point (d+1)} (hz:z∈(capUnitBall d).region.carrier):
    capsuleTransverseBase (d+1) η≤capResidual Finset.univ 1 η z ∧ capResidual Finset.univ 1 η z≤capsuleTransverseBase (d+1) η+2*η^3 := by
  have hZ:‖z‖<1:=by simpa [capUnitBall,ballRegion,mem_ball,dist_zero_right] using hz
  have H:=cap_residual_bounds (Finset.univ:Finset (Fin (d+1))) (ε:=1) zero_lt_one hη z
    (by rw [cap_unit_radial_sq];exact ⟨sq_nonneg _,by nlinarith [norm_nonneg z]⟩)
  simpa using H
theorem cap_unit_ball_smooth_lower (d:ℕ) {η:ℝ} (hη:η∈Icc (0:ℝ) 1) {f:Point (d+1)→ℝ} (hf:ContDiff ℝ 1 f):
    capsuleTransverseBase (d+1) η*‖H1Mass (capUnitBall d).region (H1SmoothValue (capUnitBall d).region f hf)‖^2≤
    robinActualQ (capUnitBall d) η (H1SmoothValue (capUnitBall d).region f hf) := by
  let K:=capUnitBall d
  let μ:=BulkMeasure K.region.carrier
  have hI (g:Point (d+1)→ℝ) (hg:Continuous g):Integrable g μ:=(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hg).integrable (by norm_num)
  have hRes:Continuous (capResidual (Finset.univ:Finset (Fin (d+1))) 1 η):=by
    unfold capResidual
    apply Continuous.sub
    · exact (continuous_finset_sum _ fun i hi=>partial_continuous ((cap_drift_smooth Finset.univ 1 η i).of_le (by simp)) i).neg
    · exact continuous_finset_sum _ (fun i hi=>(cap_drift_smooth Finset.univ 1 η i).continuous.pow 2)
  rw [cap_unit_ball_smooth_form d hf,cap_smooth_mass,←integral_const_mul]
  have H:(∫ z,capsuleTransverseBase (d+1) η*f z^2 ∂μ)≤∫ z,capResidual Finset.univ 1 η z*f z^2 ∂μ:=by
    apply integral_mono_ae (hI _ (continuous_const.mul (hf.continuous.pow 2))) (hI _ (hRes.mul (hf.continuous.pow 2)))
    filter_upwards [ae_restrict_mem K.region.open_carrier.measurableSet] with z hz
    exact mul_le_mul_of_nonneg_right (cap_unit_ball_residual d hη hz).1 (sq_nonneg _)
  exact H.trans (le_add_of_nonneg_left (integral_nonneg (fun _=>Finset.sum_nonneg fun _ _=>sq_nonneg _)))
theorem cap_unit_ball_expansion (d:ℕ) {η:ℝ} (hη:η∈Icc (0:ℝ) 1):
    capsuleTransverseBase (d+1) η≤robinEigenvalue (capUnitBall d) η 0 ∧
      robinEigenvalue (capUnitBall d) η 0≤capsuleTransverseBase (d+1) η+2*η^3 := by
  let K:=capUnitBall d
  obtain ⟨u,v,hu,hv,ho,he,hv'⟩:=robin_physical_eigenpair K hη.1
  obtain ⟨f,hf,hlim⟩:=H1_smooth_dense_sequence K.region u
  have hL:=le_of_tendsto_of_tendsto
    ((((H1Mass K.region).continuous.continuousAt.tendsto.comp hlim).norm.pow 2).const_mul (capsuleTransverseBase (d+1) η))
    (by
      have H:=robin_bilinear_tendsto K η _ _ u u hlim hlim
      simpa [robinActualQ,robinBilinear,real_inner_self_eq_norm_sq] using H)
    (Eventually.of_forall fun n=>cap_unit_ball_smooth_lower d hη (hf n))
  have H:=weak_robin_eigen_Q K he
  change robinActualQ K η u=robinEigenvalue K η 0*‖H1Mass K.region u‖^2 at H
  rw [hu,one_pow,mul_one] at H
  have hLower:capsuleTransverseBase (d+1) η≤robinEigenvalue K η 0:=by
    simpa [hu,←H,robinActualQ,robinBilinear,real_inner_self_eq_norm_sq] using hL
  let W:=capWeight (Finset.univ:Finset (Fin (d+1))) 1 η
  have hW:ContDiff ℝ 1 W:=(cap_weight_smooth _ _ _).of_le (by simp)
  let w:=H1SmoothValue K.region W hW
  have hM:0<∫ z,W z^2 ∂BulkMeasure K.region.carrier:=by
    have hI:Integrable (fun z=>W z^2) (BulkMeasure K.region.carrier):=
      (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hW.continuous).integrable_sq
    apply (integral_pos_iff_support_of_nonneg (fun _=>sq_nonneg _) hI).2
    have H:Function.support (fun z=>W z^2)=univ:=by ext z;simp [Function.mem_support,W,(cap_weight_pos Finset.univ 1 η z).ne']
    rw [H,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact K.region.open_carrier.measure_pos _ K.region.nonempty
  have hw:‖H1Mass K.region w‖≠0:=by
    have H:=cap_smooth_mass K.region W hW
    intro h;rw [h,zero_pow (by decide:2≠0)] at H
    exact hM.ne' H.symm
  have hQ:robinActualQ K η w≤(capsuleTransverseBase (d+1) η+2*η^3)*‖H1Mass K.region w‖^2:=by
    rw [cap_unit_ball_smooth_form d hW,cap_smooth_mass,←integral_const_mul]
    have h0:(∫ z,∑ i:Fin (d+1),(bulkPartial i W z-capDrift Finset.univ 1 η i z*W z)^2 ∂BulkMeasure K.region.carrier)=0:=by
      have E (i:Fin (d+1)) (z:Point (d+1)):bulkPartial i W z-capDrift Finset.univ 1 η i z*W z=0:=by
        unfold W;rw [cap_weight_partial _ one_ne_zero];ring
      simp [E]
    rw [h0,zero_add]
    have hRes:Continuous (capResidual (Finset.univ:Finset (Fin (d+1))) 1 η):=by
      unfold capResidual
      exact (continuous_finset_sum _ fun i hi=>partial_continuous ((cap_drift_smooth Finset.univ 1 η i).of_le (by simp)) i).neg.sub
        (continuous_finset_sum _ (fun i hi=>(cap_drift_smooth Finset.univ 1 η i).continuous.pow 2))
    have hI (g:Point (d+1)→ℝ) (hg:Continuous g):Integrable g (BulkMeasure K.region.carrier):=(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hg).integrable (by norm_num)
    apply integral_mono_ae (hI _ (hRes.mul (hW.continuous.pow 2))) (hI _ (continuous_const.mul (hW.continuous.pow 2)))
    filter_upwards [ae_restrict_mem K.region.open_carrier.measurableSet] with z hz
    exact mul_le_mul_of_nonneg_right (cap_unit_ball_residual d hη hz).2 (sq_nonneg _)
  exact ⟨hLower,(robin_first_rayleigh_upper K hη.1 w hw).trans ((div_le_iff₀ (sq_pos_of_ne_zero hw)).2 hQ)⟩
#print axioms cap_unit_ball_smooth_form
#print axioms cap_unit_ball_smooth_lower
#print axioms cap_unit_ball_expansion
end RobinFull
