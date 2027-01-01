import RobinCapsuleAxialMatrixLimit
import RobinFixedSmoothTrial
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2500000
theorem cap_uniform_axial_trial (d:ℕ) {D β:ℝ} (hD:0<D) {ε:ℕ→ℝ} (he:∀ n,0<ε n ∧ ε n<D/2)
    (ht:Tendsto ε atTop (𝓝 0)) {N:ℕ} {f:Fin N→Point 1→ℝ} (hf:∀ i,ContDiff ℝ 1 (f i)) {τ:ℝ} (hτ:0<τ):
    let K:=capIntervalBody (D/2) (by positivity)
    let b:=β*capBulk d/omegaCross d
    let u:=fun i=>H1SmoothValue K.region (f i) (hf i)
    let g:=fun i=>capProfileLift d (f i)
    ∀ᶠ n in atTop,∀ x:Fin N→ℝ,
      |capNormMass d D (ε n) (smoothCombination g x)-omegaCross d*‖H1Mass K.region (∑ i,x i•u i)‖^2|≤τ*coefficientEnergy x ∧
      |capNormForm d D (ε n) β (smoothCombination g x)-omegaCross d*robinActualQ K b (∑ i,x i•u i)|≤τ*coefficientEnergy x := by
  dsimp only
  let K:=capIntervalBody (D/2) (by positivity)
  let b:=β*capBulk d/omegaCross d
  let u:=fun i:Fin N=>H1SmoothValue K.region (f i) (hf i)
  let g:=fun i:Fin N=>capProfileLift d (f i)
  have hg (i:Fin N):ContDiff ℝ 1 (g i):=cap_profile_lift_smooth d (hf i)
  let S:=fun n i j=>capNormalizedMassBil d (he n).1 (he n).2 (H1SmoothValue _ (g i) (hg i)) (H1SmoothValue _ (g j) (hg j))
  let T:=fun i j=>omegaCross d*⟪H1Mass K.region (u i),H1Mass K.region (u j)⟫_ℝ
  let Q:=fun n i j=>capNormFormBil d (he n).1 (he n).2 β (H1SmoothValue _ (g i) (hg i)) (H1SmoothValue _ (g j) (hg j))
    (capBoundarySmooth d (he n).1 (he n).2 (g i) (hg i).continuous) (capBoundarySmooth d (he n).1 (he n).2 (g j) (hg j).continuous)
  let R:=fun i j=>omegaCross d*robinBilinear K b (u i) (u j)
  have hS (i j:Fin N):Tendsto (fun n=>S n i j) atTop (𝓝 (T i j)):=(cap_profile_matrix_limit d (β:=β) hD he ht (hf i) (hf j)).1
  have hQ (i j:Fin N):Tendsto (fun n=>Q n i j) atTop (𝓝 (R i j)):=(cap_profile_matrix_limit d (β:=β) hD he ht (hf i) (hf j)).2
  filter_upwards [matrix_form_uniform S T hS hτ,matrix_form_uniform Q R hQ hτ] with n hm hq x
  have ET:matrixForm T x=omegaCross d*‖H1Mass K.region (∑ i,x i•u i)‖^2:=by
    rw [robin_mass_matrix]
    unfold T matrixForm
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro j hj;ring
  have ER:matrixForm R x=omegaCross d*robinActualQ K b (∑ i,x i•u i):=by
    rw [robin_form_matrix]
    unfold R matrixForm
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i hi;apply Finset.sum_congr rfl;intro j hj;ring
  have ES:matrixForm (S n) x=capNormMass d D (ε n) (smoothCombination g x):=(cap_norm_mass_matrix d N (he n).1 (he n).2 hg x).symm
  have EQ:matrixForm (Q n) x=capNormForm d D (ε n) β (smoothCombination g x):=(cap_norm_form_matrix d N (he n).1 (he n).2 hg x).symm
  exact ⟨by simpa only [ES,ET] using hm x,by simpa only [EQ,ER] using hq x⟩
#print axioms cap_uniform_axial_trial
end RobinFull
