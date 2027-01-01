import RobinCapsuleAxialLift
import RobinCapsuleBallParam
import RobinCapsuleFullSliceIntegrable
import RobinCapsuleIntervalForm
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2400000
def capLongEnd {d:ℕ} (D ε:ℝ) (y:CrossSection d):ℝ:=D/2-ε+ε*halfHeight y
theorem cap_long_end_continuous (d:ℕ) (D:ℝ):Continuous (fun q:ℝ×CrossSection d=>capLongEnd D q.1 q.2):=by
  unfold capLongEnd halfHeight
  fun_prop
theorem cap_axial_interval_integral_limit (d:ℕ) {D:ℝ} (hD:0<D) {ε:ℕ→ℝ} (he:∀ n,0<ε n ∧ ε n<D/2)
    (ht:Tendsto ε atTop (𝓝 0)) {g:ℝ→ℝ} (hg:Continuous g):
    Tendsto (fun n=>∫ y in ball (0:CrossSection d) 1,∫ x in Ioo (-(capLongEnd D (ε n) y)) (capLongEnd D (ε n) y),g x)
      atTop (𝓝 (omegaCross d*(∫ x in Ioo (-D/2) (D/2),g x))) := by
  let P:=fun b:ℝ=>∫ x in (0:ℝ)..b,g x
  have hP:Continuous P:=intervalIntegral.continuous_primitive hg.intervalIntegrable 0
  let H:=fun q:ℝ×CrossSection d=>P (capLongEnd D q.1 q.2)-P (-(capLongEnd D q.1 q.2))
  have hH:Continuous H:=(hP.comp (cap_long_end_continuous d D)).sub (hP.comp (cap_long_end_continuous d D).neg)
  have HH:∀ b:ℝ,0<b→P b-P (-b)=∫ x in Ioo (-b) b,g x:=by
    intro b hb
    unfold P
    rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      intervalIntegral.integral_of_le (show -b≤b by linarith),integral_Ioc_eq_integral_Ioo]
  have H1:=((cap_ball_integral_continuous d hH).continuousAt.tendsto.comp ht)
  have E₀:(∫ y in ball (0:CrossSection d) 1,H (0,y))=omegaCross d*(∫ x in Ioo (-D/2) (D/2),g x):=by
    have E:(fun y:CrossSection d=>H (0,y))=(fun _=>(∫ x in Ioo (-D/2) (D/2),g x)):=by
      funext y
      change P (capLongEnd D 0 y)-P (-(capLongEnd D 0 y))=_
      simp only [capLongEnd,sub_zero,zero_mul,add_zero]
      rw [HH _ (by positivity),neg_div]
    rw [E,integral_const,smul_eq_mul]
    simp [omegaCross,Measure.real]
  rw [E₀] at H1
  apply H1.congr'
  exact Eventually.of_forall fun n=>by
    apply integral_congr_ae
    exact ae_of_all _ fun y=>HH _ (by unfold capLongEnd;have hp:=mul_nonneg (he n).1.le (Real.sqrt_nonneg (1-‖y‖^2));unfold halfHeight;linarith [(he n).2])
theorem cap_axial_end_limit (d:ℕ) (D:ℝ) {ε:ℕ→ℝ} (ht:Tendsto ε atTop (𝓝 0)) {p:ℝ→ℝ} (hp:Continuous p):
    Tendsto (fun n=>capEndMass d D (ε n) (capAxialLift d p)) atTop
      (𝓝 (capBulk d*(p (-D/2)^2+p (D/2)^2))) := by
  let H:=fun q:ℝ×CrossSection d=>halfHeight q.2*(p (capLongEnd D q.1 q.2)^2+p (-(capLongEnd D q.1 q.2))^2)
  have hH:Continuous H:=by
    have hh:Continuous (halfHeight:CrossSection d→ℝ):=by unfold halfHeight;fun_prop
    exact (hh.comp continuous_snd).mul (((hp.comp (cap_long_end_continuous d D)).pow 2).add ((hp.comp (cap_long_end_continuous d D).neg).pow 2))
  have HH:=((cap_ball_integral_continuous d hH).continuousAt.tendsto.comp ht)
  have E₀:(∫ y in ball (0:CrossSection d) 1,H (0,y))=capBulk d*(p (-D/2)^2+p (D/2)^2):=by
    unfold H capLongEnd
    simp only [sub_zero,zero_mul,add_zero,neg_div]
    rw [integral_mul_const,←cap_bulk_real_slice,add_comm]
  rw [E₀] at HH
  apply HH.congr'
  exact Eventually.of_forall fun n=>by
    unfold capEndMass H capLongEnd
    simp_rw [cap_axial_lift_pull]
    rfl
theorem cap_axial_mass_form_limit (d:ℕ) {D β:ℝ} (hD:0<D) {ε:ℕ→ℝ} (he:∀ n,0<ε n ∧ ε n<D/2)
    (ht:Tendsto ε atTop (𝓝 0)) {p:ℝ→ℝ} (hp:ContDiff ℝ 1 p):
    Tendsto (fun n=>capNormMass d D (ε n) (capAxialLift d p)) atTop (𝓝 (omegaCross d*capScalarMass (D/2) p)) ∧
    Tendsto (fun n=>capNormForm d D (ε n) β (capAxialLift d p)) atTop (𝓝 (omegaCross d*capScalarForm (D/2) (β*capBulk d/omegaCross d) p)) := by
  have hm:=cap_axial_interval_integral_limit d hD he ht (hp.continuous.pow 2)
  have hg:=cap_axial_interval_integral_limit d hD he ht ((hp.continuous_deriv (by simp)).pow 2)
  have hE:=cap_axial_end_limit d D ht hp.continuous
  have E (n:ℕ):capNormMass d D (ε n) (capAxialLift d p)=∫ y in ball (0:CrossSection d) 1,∫ x in Ioo (-(capLongEnd D (ε n) y)) (capLongEnd D (ε n) y),p x^2:=by
    unfold capNormMass
    rw [cap_full_slice_readout d (he n).1 (he n).2 ((cap_axial_lift_smooth d hp).continuous.pow 2)]
    unfold capFullSlice capLongEnd
    simp_rw [cap_axial_lift_pull]
  have E' (n:ℕ):capNormGrad d D (ε n) (capAxialLift d p)=∫ y in ball (0:CrossSection d) 1,∫ x in Ioo (-(capLongEnd D (ε n) y)) (capLongEnd D (ε n) y),(deriv p x)^2:=by
    unfold capNormGrad
    rw [cap_full_slice_readout d (he n).1 (he n).2 (gradient_sq_continuous (cap_axial_lift_smooth d hp))]
    unfold capFullSlice capLongEnd
    simp_rw [cap_axial_lift_gradient d hp]
    have EX (x:ℝ) (y:CrossSection d):capsuleAxial d (capCrossPull d (ε n) (x,y))=x:=by unfold capCrossPull capsuleAxial;rw [MeasurableEquiv.apply_symm_apply]
    simp_rw [EX]
  refine ⟨?_,?_⟩
  · unfold capScalarMass
    simp only [neg_div] at hm
    exact hm.congr' (Eventually.of_forall fun n=>(E n).symm)
  · have H:=hg.add (hE.const_mul β)
    have E₀:omegaCross d*(∫ x in Ioo (-D/2) (D/2),(deriv p x)^2)+β*(capBulk d*(p (-D/2)^2+p (D/2)^2))=
      omegaCross d*capScalarForm (D/2) (β*capBulk d/omegaCross d) p:=by
      unfold capScalarForm
      rw [neg_div]
      field_simp [(cap_cross_volume_pos d).ne']
    rw [E₀] at H
    apply H.congr'
    exact Eventually.of_forall fun n=>by
      change _+β*capEndMass d D (ε n) (capAxialLift d p)=capNormGrad d D (ε n) (capAxialLift d p)+_
      rw [E' n]
#print axioms cap_long_end_continuous
#print axioms cap_axial_interval_integral_limit
#print axioms cap_axial_end_limit
#print axioms cap_axial_mass_form_limit
end RobinFull
