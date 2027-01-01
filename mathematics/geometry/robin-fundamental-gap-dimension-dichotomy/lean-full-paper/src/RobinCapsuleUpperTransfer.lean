import RobinCapsuleWeightedSandwich
import RobinCapsuleSmoothTrials
import RobinCapsuleLowerActual
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2500000
def capUpperB (d:ℕ) (ε β Q M:ℝ):ℝ:=(1+ε*β/(d+3))*Q/(exp (-(ε*β))*M)+2*ε*β^3
theorem cap_actual_upper_transfer (d k:ℕ) {D ε β m q:ℝ} (hε:0<ε) (hD:ε<D/2) (hβ:0≤β) (hη:ε*β≤1)
    (hm:0<m) (hq:0≤q) {f:Fin (k+1)→Ambient d→ℝ} (hf:∀ i,ContDiff ℝ 1 (f i))
    (hM:∀ x,m*coefficientEnergy x≤capNormMass d D ε (smoothCombination f x))
    (hQ:∀ x,capNormForm d D ε β (smoothCombination f x)≤q*coefficientEnergy x):
    robinEigenvalue (capsuleActualCentered d D ε hε hD) β k-capShift d ε β≤capUpperB d ε β q m := by
  let K:=capsuleActualCentered d D ε hε hD
  let W:=capWeight (capTransverseIndices d) ε (ε*β)
  let c:=ε^(d+1)
  let l:=exp (-(ε*β))
  let u:=1+ε*β/(d+3)
  let e:=2*ε*β^3
  let B:=capUpperB d ε β q m
  have hc:0<c:=pow_pos hε _
  have hl:0<l:=exp_pos _
  have hu:0≤u:=by unfold u;positivity
  have he:0≤e:=by unfold e;positivity
  have hB:0≤B:=by unfold B capUpperB;positivity
  let g:=fun i z=>W z*f i z
  have hg (i:Fin (k+1)):ContDiff ℝ 1 (g i):=((cap_weight_smooth _ _ _).of_le (by simp)).mul (hf i)
  have hW (x:Fin (k+1)→ℝ): (fun z=>W z*smoothCombination f x z)=smoothCombination g x:=by
    funext z
    unfold smoothCombination g
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i hi;ring
  have hShift:0≤capShift d ε β:=div_nonneg (robin_eigenvalue_nonnegative (capUnitBall d) (mul_nonneg hε.le hβ) 0) (sq_nonneg _)
  have HS (x:Fin (k+1)→ℝ):
    let G:=smoothCombination g x
    let M:=‖H1Mass K.region (H1SmoothValue K.region G (smooth_combination_smooth hg x))‖^2/c
    l*(m*coefficientEnergy x)≤M ∧
      robinActualQ K β (H1SmoothValue K.region G (smooth_combination_smooth hg x))/c-capShift d ε β*M≤u*(q*coefficientEnergy x)+e*M := by
    dsimp only
    let F:=smoothCombination f x
    let G:=smoothCombination g x
    have hF:=smooth_combination_smooth hf x
    have hW':ContDiff ℝ 1 (fun z=>W z*F z):=((cap_weight_smooth _ _ _).of_le (by simp)).mul hF
    have hV:=H1_smooth_value_congr K.region hW' (smooth_combination_smooth hg x) (hW x)
    have H:=cap_weighted_sandwich d hε hD hβ hη hF
    dsimp only at H
    change _≤‖H1Mass K.region (H1SmoothValue K.region (fun z=>W z*F z) hW')‖^2/c ∧ _≤_ ∧ _≤_ ∧ _≤_ at H
    rw [hV] at H
    exact ⟨(mul_le_mul_of_nonneg_left (hM x) hl.le).trans H.1,H.2.2.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hQ x) hu) _)⟩
  suffices robinEigenvalue K β k≤capShift d ε β+B by linarith
  apply robin_smooth_rayleigh_upper K hβ (add_nonneg hShift hB) k hg
  · intro x hx
    have H:=HS x
    dsimp only at H
    have H':= (mul_pos hl (mul_pos hm (coefficient_energy_positive hx))).trans_le H.1
    by_contra! hh
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hh hc.le)) H'
  · intro x
    have H:=HS x
    dsimp only at H
    have H1:=mul_le_mul_of_nonneg_left H.1 (div_nonneg (mul_nonneg hu hq) (mul_nonneg hl.le hm.le))
    rw [←mul_assoc l,←mul_assoc,div_mul_cancel₀ _ (mul_ne_zero hl.ne' hm.ne')] at H1
    have H2:robinActualQ K β (H1SmoothValue K.region (smoothCombination g x) (smooth_combination_smooth hg x))/c≤
      (capShift d ε β+B)*(‖H1Mass K.region (H1SmoothValue K.region (smoothCombination g x) (smooth_combination_smooth hg x))‖^2/c):=by
      unfold B capUpperB
      change _≤(capShift d ε β+(u*q/(l*m)+e))*_
      nlinarith only [H.2,H1]
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right hc] at H2
    exact H2
#print axioms cap_actual_upper_transfer
end RobinFull
