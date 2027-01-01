import RobinCapsuleLowerActual
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2100000
theorem cap_shift_eigen_lower (d k:ℕ) {D ε β:ℝ} (hε:0<ε) (hD:ε<D/2) (hβ:0≤β) (hη:ε*β≤1):
    -(2*ε*β^3)≤robinEigenvalue (capsuleActualCentered d D ε hε hD) β k-capShift d ε β := by
  by_contra! H
  let K:=capsuleActualCentered d D ε hε hD
  let c:=ε^(d+1)
  let e:=2*ε*β^3
  let l:=exp (-(ε*β))
  have hc:0<c:=pow_pos hε _
  have hL:robinEigenvalue K β k<capShift d ε β-e:=by unfold e;linarith
  let E:ℝ:=(robinEigenvalue K β k+capShift d ε β-e)/2
  have hE:robinEigenvalue K β k<E:=by unfold E;linarith
  have hE':E<capShift d ε β-e:=by unfold E;linarith
  obtain ⟨g,hg,hPos,hQ⟩:=robin_smooth_relative_trial K hβ k hE
  let x:Fin (k+1)→ℝ:=fun _=>1
  have hx:x≠0:=by intro h;have H:=congrFun h (0:Fin (k+1));norm_num [x] at H
  let G:=smoothCombination g x
  let F:=capUnweight d ε β G
  have hF:=cap_unweight_smooth d ε β (smooth_combination_smooth hg x)
  let W:=capWeight (capTransverseIndices d) ε (ε*β)
  have hW:ContDiff ℝ 1 (fun z=>W z*F z):=((cap_weight_smooth _ _ _).of_le (by simp)).mul hF
  have hV:=H1_smooth_value_congr K.region hW (smooth_combination_smooth hg x) (cap_unweight_inverse d ε β G)
  have HS:=cap_weighted_sandwich d hε hD hβ hη hF
  dsimp only at HS
  change _≤‖H1Mass K.region (H1SmoothValue K.region (fun z=>W z*F z) hW)‖^2/c ∧ _≤_ ∧ _≤_ ∧ _≤_ at HS
  rw [hV] at HS
  have hQ':=div_le_div_of_nonneg_right (hQ x) hc.le
  rw [mul_div_assoc] at hQ'
  have hm:0<‖H1Mass K.region (H1SmoothValue K.region G (smooth_combination_smooth hg x))‖^2/c:=div_pos (hPos x hx) hc
  have hNeg:=mul_neg_of_neg_of_pos (show E-capShift d ε β+e<0 by linarith) hm
  have hPos':0≤l*capNormForm d D ε β F:=mul_nonneg (exp_pos _).le (cap_norm_form_nonneg d hε hβ F)
  linarith [HS.2.2.1]
#print axioms cap_shift_eigen_lower
end RobinFull
