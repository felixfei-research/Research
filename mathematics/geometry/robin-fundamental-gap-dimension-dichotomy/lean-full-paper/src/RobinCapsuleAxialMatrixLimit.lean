import RobinCapsuleMatrixPolarization
import RobinCapsuleAxialLimits
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2700000
def capProfileLift (d:ℕ) (f:Point 1→ℝ):Ambient d→ℝ:=capAxialLift d (fun x=>f (capIntervalCoord.symm x))
theorem cap_profile_lift_smooth (d:ℕ) {f:Point 1→ℝ} (hf:ContDiff ℝ 1 f):ContDiff ℝ 1 (capProfileLift d f):=
  cap_axial_lift_smooth d (hf.comp capIntervalCoord.symm.toContinuousLinearEquiv.contDiff)
theorem cap_profile_lift_limit (d:ℕ) {D β:ℝ} (hD:0<D) {ε:ℕ→ℝ} (he:∀ n,0<ε n ∧ ε n<D/2)
    (ht:Tendsto ε atTop (𝓝 0)) {f:Point 1→ℝ} (hf:ContDiff ℝ 1 f):
    let K:=capIntervalBody (D/2) (by positivity)
    let u:=H1SmoothValue K.region f hf
    Tendsto (fun n=>capNormMass d D (ε n) (capProfileLift d f)) atTop (𝓝 (omegaCross d*‖H1Mass K.region u‖^2)) ∧
    Tendsto (fun n=>capNormForm d D (ε n) β (capProfileLift d f)) atTop (𝓝 (omegaCross d*robinActualQ K (β*capBulk d/omegaCross d) u)) := by
  dsimp only
  rw [cap_interval_smooth_mass,cap_interval_smooth_form]
  exact cap_axial_mass_form_limit d hD he ht (hf.comp capIntervalCoord.symm.toContinuousLinearEquiv.contDiff)
theorem cap_profile_matrix_limit (d:ℕ) {D β:ℝ} (hD:0<D) {ε:ℕ→ℝ} (he:∀ n,0<ε n ∧ ε n<D/2)
    (ht:Tendsto ε atTop (𝓝 0)) {f g:Point 1→ℝ} (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g):
    let K:=capIntervalBody (D/2) (by positivity)
    let U:=H1SmoothValue K.region f hf
    let V:=H1SmoothValue K.region g hg
    let F:=capProfileLift d f
    let G:=capProfileLift d g
    let hF:=cap_profile_lift_smooth d hf
    let hG:=cap_profile_lift_smooth d hg
    Tendsto (fun n=>capNormalizedMassBil d (he n).1 (he n).2 (H1SmoothValue _ F hF) (H1SmoothValue _ G hG)) atTop
      (𝓝 (omegaCross d*⟪H1Mass K.region U,H1Mass K.region V⟫_ℝ)) ∧
    Tendsto (fun n=>capNormFormBil d (he n).1 (he n).2 β (H1SmoothValue _ F hF) (H1SmoothValue _ G hG)
      (capBoundarySmooth d (he n).1 (he n).2 F hF.continuous) (capBoundarySmooth d (he n).1 (he n).2 G hG.continuous)) atTop
      (𝓝 (omegaCross d*robinBilinear K (β*capBulk d/omegaCross d) U V)) := by
  dsimp only
  let K:=capIntervalBody (D/2) (by positivity)
  let U:=H1SmoothValue K.region f hf
  let V:=H1SmoothValue K.region g hg
  let b:=β*capBulk d/omegaCross d
  let F:=capProfileLift d f
  let G:=capProfileLift d g
  have hF:=cap_profile_lift_smooth d hf
  have hG:=cap_profile_lift_smooth d hg
  have HL:=cap_profile_lift_limit d (β:=β) hD he ht (f:=f+g) (hf.add hg)
  have Hf:=cap_profile_lift_limit d (β:=β) hD he ht hf
  have Hg:=cap_profile_lift_limit d (β:=β) hD he ht hg
  have E:capProfileLift d (f+g)=F+G:=rfl
  have EM:omegaCross d*‖H1Mass K.region (U+V)‖^2-omegaCross d*‖H1Mass K.region U‖^2-omegaCross d*‖H1Mass K.region V‖^2=
      2*(omegaCross d*⟪H1Mass K.region U,H1Mass K.region V⟫_ℝ):=by
    rw [map_add,norm_add_sq_real];ring
  have EQ:omegaCross d*robinActualQ K b (U+V)-omegaCross d*robinActualQ K b U-omegaCross d*robinActualQ K b V=
      2*(omegaCross d*robinBilinear K b U V):=by rw [robin_Q_polarization];ring
  have Hm:=((HL.1.sub Hf.1).sub Hg.1).div_const 2
  have Hq:=((HL.2.sub Hf.2).sub Hg.2).div_const 2
  dsimp only at Hm Hq
  rw [E,H1_smooth_value_add _ (f:=f) (g:=g) hf hg] at Hm Hq
  change Tendsto _ _ (𝓝 ((omegaCross d*‖H1Mass K.region (U+V)‖^2-omegaCross d*‖H1Mass K.region U‖^2-omegaCross d*‖H1Mass K.region V‖^2)/2)) at Hm
  change Tendsto _ _ (𝓝 ((omegaCross d*robinActualQ K b (U+V)-omegaCross d*robinActualQ K b U-omegaCross d*robinActualQ K b V)/2)) at Hq
  rw [EM,mul_div_cancel_left₀ _ (by norm_num: (2:ℝ)≠0)] at Hm
  rw [EQ,mul_div_cancel_left₀ _ (by norm_num: (2:ℝ)≠0)] at Hq
  constructor
  · exact Hm.congr' (Eventually.of_forall fun n=>(cap_norm_mass_polar d (he n).1 (he n).2 hF hG).symm)
  · exact Hq.congr' (Eventually.of_forall fun n=>(cap_norm_form_polar d (he n).1 (he n).2 hF hG).symm)
#print axioms cap_profile_lift_limit
#print axioms cap_profile_matrix_limit
end RobinFull
