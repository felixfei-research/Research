import RobinCapsuleFactorLimits
import RobinCapsuleIntervalContinuity
import RobinCapsuleShiftLower
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2200000
theorem cap_eventual_lower_limit (d k:ℕ) {D β:ℝ} (hD:0<D) (hβ:0≤β) {ε:ℕ→ℝ} (he:∀ n,0<ε n ∧ ε n<D/2)
    (ht:Tendsto ε atTop (𝓝 0)) {s:ℝ}
    (hs:s<robinEigenvalue (capIntervalBody (D/2) (by positivity)) (β*capBulk d/omegaCross d) k):
    ∀ᶠ n in atTop,s<robinEigenvalue (capsuleActualCentered d D (ε n) (he n).1 (he n).2) β k-capShift d (ε n) β := by
  have hη:∀ᶠ n in atTop,ε n*β≤1:=((ht.mul_const β).eventually (gt_mem_nhds (show 0*β<1 by simp))).mono fun _ hn=>hn.le
  by_cases hS:s<0
  · have hE:Tendsto (fun n=> -(2*ε n*β^3)) atTop (𝓝 0):=by simpa using ((ht.const_mul 2).mul_const (β^3)).neg
    filter_upwards [hη,hE.eventually (lt_mem_nhds hS)] with n hη' hn
    exact hn.trans_le (cap_shift_eigen_lower d k (he n).1 (he n).2 hβ hη')
  · let b:=β*capBulk d/omegaCross d
    let L:=robinEigenvalue (capIntervalBody (D/2) (by positivity)) b k
    let E:ℝ:=(s+L)/2
    have hE0:0≤E:=by unfold E;have h1:0≤s:=le_of_not_gt hS;linarith
    have hEs:s<E:=by unfold E;linarith
    have hEL:E<L:=by unfold E;linarith
    obtain ⟨C,hC,hP⟩:=cap_actual_lower_comparison d
    have ha (n:ℕ):0<D/2-ε n:=sub_pos.mpr (he n).2
    have hL:=cap_interval_eigen_continuity (a:=D/2) (by positivity) ha (by simpa using (tendsto_const_nhds (x:=D/2)).sub ht)
      (b:=b) (div_nonneg (mul_nonneg hβ (cap_bulk_pos d).le) (cap_cross_volume_pos d).le) k
    have hM:=cap_lower_mass_factor_limit C D β E hD ht
    have hF:=cap_form_factor_limit C D β hD he ht
    have hB:=cap_lowerB_limit β E ht
    have hUpper:Tendsto (fun n=>capFormFactor C (D/2-ε n) (ε n) β (sqrt (ε n))*capLowerB (ε n) β E/
      capLowerMassFactor C (D/2-ε n) (ε n) (capLowerB (ε n) β E)) atTop (𝓝 E):=by simpa using (hF.mul hB).div hM one_ne_zero
    let m:ℝ:=(E+L)/2
    have hEm:E<m:=by unfold m;linarith
    have hmL:m<L:=by unfold m;linarith
    filter_upwards [hη,hM.eventually (lt_mem_nhds zero_lt_one),hUpper.eventually (gt_mem_nhds hEm),hL.eventually (lt_mem_nhds hmL)] with n hη' hM' hU' hL'
    by_contra! hn
    have H:=hP (he n).1 (he n).2 hβ (sqrt_pos.2 (he n).1) hη' hE0 hM' k (hn.trans_lt hEs)
    exact (not_lt_of_ge H) (hU'.trans hL')
#print axioms cap_eventual_lower_limit
end RobinFull
