import RobinCapsuleProfileBounds
import RobinCapsuleProfileLinear
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2400000
def capLowerMassFactor (C a ε B:ℝ):ℝ:=1-2*ε*(1/a+1)-capMassErr C a ε*B
theorem cap_profile_trial_transfer (d:ℕ):
    ∃ C:ℝ,0<C ∧ ∀ {D ε β δ B:ℝ} (hε:0<ε) (hD:ε<D/2) (hβ:0≤β) (hδ:0<δ) (hB:0≤B)
      (hM:0<capLowerMassFactor C (D/2-ε) ε B) (k:ℕ)
      {f:Fin (k+1)→Ambient d→ℝ} (hf:∀ i,ContDiff ℝ 1 (f i)),
      (∀ x,x≠0→0<capNormMass d D ε (smoothCombination f x))→
      (∀ x,capNormForm d D ε β (smoothCombination f x)≤B*capNormMass d D ε (smoothCombination f x))→
      robinEigenvalue (capIntervalBody (D/2-ε) (by linarith)) (β*capBulk d/omegaCross d) k≤
        capFormFactor C (D/2-ε) ε β δ*B/capLowerMassFactor C (D/2-ε) ε B := by
  obtain ⟨C,hC,hP⟩:=cap_profile_bounds d
  refine ⟨C,hC,?_⟩
  intro D ε β δ B hε hD hβ hδ hB hM k f hf hPos hQ
  let a:=D/2-ε
  have ha:0<a:=by dsimp [a];linarith
  let K:=capIntervalBody a ha
  let b:=β*capBulk d/omegaCross d
  have hb:0≤b:=div_nonneg (mul_nonneg hβ (cap_bulk_pos d).le) (cap_cross_volume_pos d).le
  let p:=fun i:Fin (k+1)=>(capCrossMean d ε (f i))∘capIntervalCoord
  have hp (i:Fin (k+1)):ContDiff ℝ 1 (p i):=(cap_cross_mean_contDiff d ε (hf i)).comp capIntervalCoord.toContinuousLinearEquiv.contDiff
  let L:=capLowerMassFactor C a ε B
  let U:=capFormFactor C a ε β δ
  have hL:0<L:=hM
  have hU:0≤U:=by unfold U capFormFactor capSeamErr;positivity
  have hErr:0≤capMassErr C a ε:=by unfold capMassErr;positivity
  have hBound (x:Fin (k+1)→ℝ):
    let g:=smoothCombination f x
    L*capNormMass d D ε g≤omegaCross d*capScalarMass a (capCrossMean d ε g) ∧
      omegaCross d*capScalarForm a b (capCrossMean d ε g)≤U*B*capNormMass d D ε g := by
    dsimp only
    have H:=hP hε hD hβ hδ (smooth_combination_smooth hf x)
    dsimp only at H
    have hT:=mul_le_mul_of_nonneg_left (hQ x) hErr
    refine ⟨?_,?_⟩
    · change _≤omegaCross d*capScalarMass a _
      unfold L capLowerMassFactor
      nlinarith only [H.1,hT]
    · exact H.2.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (hQ x) hU)
  change robinEigenvalue K b k≤U*B/L
  apply robin_smooth_rayleigh_upper K hb (div_nonneg (mul_nonneg hU hB) hL.le) k hp
  · intro x hx
    have H:=hBound x
    dsimp only at H
    have hs:=cap_cross_mean_contDiff d ε (smooth_combination_smooth hf x)
    have E:‖H1Mass K.region (H1SmoothValue K.region (smoothCombination p x) (smooth_combination_smooth hp x))‖^2=
        capScalarMass a (capCrossMean d ε (smoothCombination f x)) := by
      have E:=cap_profile_combo d (k+1) ε hf x
      rw [cap_interval_smooth_mass]
      congr 1
      funext t
      rw [←E]
      simp
    rw [E]
    by_contra! hh
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (cap_cross_volume_pos d).le hh)) ((mul_pos hL (hPos x hx)).trans_le H.1)
  · intro x
    have H:=hBound x
    dsimp only at H
    have hs:=cap_cross_mean_contDiff d ε (smooth_combination_smooth hf x)
    have E:‖H1Mass K.region (H1SmoothValue K.region (smoothCombination p x) (smooth_combination_smooth hp x))‖^2=
        capScalarMass a (capCrossMean d ε (smoothCombination f x)) := by
      rw [cap_interval_smooth_mass]
      congr 1
      funext t
      rw [←cap_profile_combo d (k+1) ε hf x]
      simp
    have E':robinActualQ K b (H1SmoothValue K.region (smoothCombination p x) (smooth_combination_smooth hp x))=
        capScalarForm a b (capCrossMean d ε (smoothCombination f x)) := by
      rw [cap_interval_smooth_form]
      congr 1
      funext t
      rw [←cap_profile_combo d (k+1) ε hf x]
      simp
    rw [E,E']
    apply le_of_mul_le_mul_left _ (cap_cross_volume_pos d)
    apply H.2.trans
    have H':=mul_le_mul_of_nonneg_left H.1 (div_nonneg (mul_nonneg hU hB) hL.le)
    rw [←mul_assoc,div_mul_cancel₀ _ hL.ne'] at H'
    exact H'.trans_eq (by ring)
#print axioms cap_profile_trial_transfer
end RobinFull
