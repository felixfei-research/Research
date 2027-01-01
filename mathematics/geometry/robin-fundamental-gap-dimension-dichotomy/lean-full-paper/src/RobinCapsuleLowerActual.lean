import RobinCapsuleLowerTransfer
import RobinCapsuleWeightedSandwich
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2800000
theorem H1_smooth_value_congr {dim:ℕ} (K:Region dim) {f g:Point dim→ℝ} (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g) (he:f=g):
    H1SmoothValue K f hf=H1SmoothValue K g hg := by subst g;rfl
def capLowerB (ε β E:ℝ):ℝ:=exp (ε*β)*(E+2*ε*β^3)
theorem cap_actual_lower_comparison (d:ℕ):
    ∃ C:ℝ,0<C ∧ ∀ {D ε β δ E:ℝ} (hε:0<ε) (hD:ε<D/2) (hβ:0≤β) (hδ:0<δ) (hη:ε*β≤1) (hE:0≤E)
      (hM:0<capLowerMassFactor C (D/2-ε) ε (capLowerB ε β E)) (k:ℕ),
      robinEigenvalue (capsuleActualCentered d D ε hε hD) β k-capShift d ε β<E→
      robinEigenvalue (capIntervalBody (D/2-ε) (by linarith)) (β*capBulk d/omegaCross d) k≤
        capFormFactor C (D/2-ε) ε β δ*capLowerB ε β E/capLowerMassFactor C (D/2-ε) ε (capLowerB ε β E) := by
  obtain ⟨C,hC,hP⟩:=cap_profile_trial_transfer d
  refine ⟨C,hC,?_⟩
  intro D ε β δ E hε hD hβ hδ hη hE hM k hLam
  let K:=capsuleActualCentered d D ε hε hD
  let B:=capLowerB ε β E
  have hB:0≤B:=by unfold B capLowerB;positivity
  have hLam':robinEigenvalue K β k<capShift d ε β+E:=by linarith
  obtain ⟨g,hg,hPos,hQ⟩:=robin_smooth_relative_trial K hβ k hLam'
  let f:=fun i:Fin (k+1)=>capUnweight d ε β (g i)
  have hf (i:Fin (k+1)):ContDiff ℝ 1 (f i):=cap_unweight_smooth d ε β (hg i)
  have hU (x:Fin (k+1)→ℝ):capUnweight d ε β (smoothCombination g x)=smoothCombination f x:=cap_unweight_combo d (k+1) ε β g x
  let c:=ε^(d+1)
  have hc:0<c:=pow_pos hε _
  have H (x:Fin (k+1)→ℝ):
      let F:=smoothCombination f x
      let G:=smoothCombination g x
      let M:=‖H1Mass K.region (H1SmoothValue K.region G (smooth_combination_smooth hg x))‖^2/c
      M≤capNormMass d D ε F ∧
      exp (-(ε*β))*capNormForm d D ε β F≤(E+2*ε*β^3)*M := by
    dsimp only
    let F:=smoothCombination f x
    let G:=smoothCombination g x
    let W:=capWeight (capTransverseIndices d) ε (ε*β)
    have he:(fun z=>W z*F z)=G:=by unfold F G;rw [←hU x];exact cap_unweight_inverse d ε β G
    have hF:=smooth_combination_smooth hf x
    have hW:ContDiff ℝ 1 (fun z=>W z*F z):=((cap_weight_smooth _ _ _).of_le (by simp)).mul hF
    have hV:=H1_smooth_value_congr K.region hW (smooth_combination_smooth hg x) he
    have HS:=cap_weighted_sandwich d hε hD hβ hη hF
    dsimp only at HS
    change _≤‖H1Mass K.region (H1SmoothValue K.region (fun z=>W z*F z) hW)‖^2/c ∧
      _≤_ ∧ _≤_ ∧ _≤_ at HS
    rw [hV] at HS
    have HQ:=hQ x
    have hQ' := div_le_div_of_nonneg_right HQ hc.le
    rw [mul_div_assoc] at hQ'
    refine ⟨HS.2.1,?_⟩
    linarith [HS.2.2.1]
  apply hP hε hD hβ hδ hB hM k hf
  · intro x hx
    have HH:=H x
    dsimp only at HH
    exact (div_pos (hPos x hx) hc).trans_le HH.1
  · intro x
    have HH:=H x
    dsimp only at HH
    have hC0:0≤E+2*ε*β^3:=by positivity
    have HH1:=HH.2.trans (mul_le_mul_of_nonneg_left HH.1 hC0)
    have H' := mul_le_mul_of_nonneg_left HH1 (exp_pos (ε*β)).le
    rw [←mul_assoc,←exp_add,show ε*β+ -(ε*β)=0 by ring,exp_zero,one_mul,←mul_assoc] at H'
    exact H'
#print axioms H1_smooth_value_congr
#print axioms cap_actual_lower_comparison
end RobinFull
