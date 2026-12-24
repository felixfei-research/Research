import LiebActualSmoothMinExactEventually

/-! Removal of both actual smoothing and denominator regularization at
fixed positive slack. The r-weighted derivative is the correct finite
limit at density nodes, using actual root-jet locality. -/
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace BigOperators
namespace LiebFiniteSpinSewing

theorem actual_smooth_slack_scalar_weighted_limits
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (ε κ : ℕ→ℝ) (hε : ∀ n,0<ε n) (hκ : ∀ n,0<κ n)
    (hεL : Tendsto ε atTop (𝓝 0)) (hκL : Tendsto κ atTop (𝓝 0))
    (r s R S : ℝ) (hr : 0≤r) (hs : 0≤s) (hrZ : r=0→R=0) (hsZ : s=0→S=0) :
    let m := if s<r then S else R
    let D := slackC δ*(m-slackMinRatio r s*R)
    Tendsto (fun n=>actualSmoothTheta δ (ε n) (κ n) r s) atTop (𝓝 (slackTheta δ r s)) ∧
    Tendsto (fun n=>actualSmoothH δ (ε n) (κ n) r s) atTop (𝓝 (slackH δ r s)) ∧
    Tendsto (fun n=>r*(actualSmoothThetaR δ (ε n) (κ n) r s*R+
      actualSmoothThetaS δ (ε n) (κ n) r s*S)) atTop (𝓝 D) ∧
    Tendsto (fun n=>r*(actualSmoothHR δ (ε n) (κ n) r s*R+
      actualSmoothHS δ (ε n) (κ n) r s*S)) atTop (𝓝 (-(slackTheta δ r s/slackH δ r s)*D)) := by
  let m := if s<r then S else R
  let D := slackC δ*(m-slackMinRatio r s*R)
  have hM := actual_smooth_min_pair_eventual_jet κ hκ hκL r s R S hr hs hrZ hsZ
  have hP := actual_smooth_pos_part_eventual_exact κ hκ hκL r
  have hP0 : Tendsto (fun n=>actualSmoothPosPart (κ n) r) atTop (𝓝 r) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hP] with n hn
    simpa only [max_eq_left hr] using hn.1.symm
  have hM0 : Tendsto (fun n=>actualSmoothMinPair (κ n) r s) atTop (𝓝 (min r s)) :=
    tendsto_const_nhds.congr' (hM.mono fun _ h=>h.1.symm)
  have hDen : Tendsto (fun n=>actualSmoothPosPart (κ n) r+ε n) atTop (𝓝 r) := by
    simpa only [add_zero] using hP0.add hεL
  have hT : Tendsto (fun n=>actualSmoothTheta δ (ε n) (κ n) r s) atTop (𝓝 (slackTheta δ r s)) := by
    by_cases hz : r=0
    · subst r
      have hMZero n : actualSmoothMinPair (κ n) 0 s=0 := le_antisymm
        (by simpa only [(actual_smooth_pos_part_zero (κ n) 0 (hκ n) le_rfl).1] using (actual_smooth_min_pair_bounds (κ n) 0 s (hκ n)).2)
        (actual_smooth_min_pair_bounds (κ n) 0 s (hκ n)).1
      simp only [slackTheta,lt_self_iff_false,if_false,actualSmoothTheta,hMZero,mul_zero,zero_div]
      exact tendsto_const_nhds
    · have hp : 0<r := lt_of_le_of_ne hr (Ne.symm hz)
      simpa only [actualSmoothTheta,slackTheta,if_pos hp] using ((tendsto_const_nhds (x:=slackC δ)).mul hM0).div hDen hz
  have hH : Tendsto (fun n=>actualSmoothH δ (ε n) (κ n) r s) atTop (𝓝 (slackH δ r s)) :=
    (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds (x:=(1:ℝ))).sub (hT.pow 2))
  have hD : Tendsto (fun n=>r*(actualSmoothThetaR δ (ε n) (κ n) r s*R+
      actualSmoothThetaS δ (ε n) (κ n) r s*S)) atTop (𝓝 D) := by
    by_cases hz : r=0
    · simp [hz,hrZ hz,slackMinRatio,D,m,show ¬s<0 from not_lt.mpr hs,zero_mul]
    · have hp : 0<r := lt_of_le_of_ne hr (Ne.symm hz)
      let den n := actualSmoothPosPart (κ n) r+ε n
      have hDenN n : den n≠0 := (add_pos_of_nonneg_of_pos (actual_smooth_pos_part_bounds _ _ (hκ n)).1 (hε n)).ne'
      have hq : Tendsto (fun n=>actualSmoothMinPair (κ n) r s/den n) atTop (𝓝 (min r s/r)) := hM0.div hDen hz
      have hf : Tendsto (fun n=>r/den n*slackC δ) atTop (𝓝 (slackC δ)) := by
        simpa only [div_self hz,one_mul] using (((tendsto_const_nhds (x:=r)).div hDen hz).mul (tendsto_const_nhds (x:=slackC δ)))
      have h := hf.mul ((tendsto_const_nhds (x:=m)).sub (hq.mul (tendsto_const_nhds (x:=R))))
      have h' : Tendsto (fun n=>r/den n*slackC δ*(m-(actualSmoothMinPair (κ n) r s/den n)*R)) atTop (𝓝 D) := by
        simpa only [D,slackMinRatio,if_pos hp] using h
      apply h'.congr'
      filter_upwards [hM] with n hn
      have hEq : r*(actualSmoothThetaR δ (ε n) (κ n) r s*R+actualSmoothThetaS δ (ε n) (κ n) r s*S)=
          r/den n*slackC δ*
          (actualSmoothMinRJet (κ n) r s*R+actualSmoothMinSJet (κ n) r s*S-
          (actualSmoothMinPair (κ n) r s/den n)*(actualSmoothPosPartJet (κ n) r*R)) := by
        unfold actualSmoothThetaR actualSmoothThetaS den
        ring
      rw [hEq,hn.2.1,hn.2.2]
  refine ⟨hT,hH,hD,?_⟩
  have hh : 0<slackH δ r s := hδ.trans_le (actual_slack_partition_bounds δ r s hδ.le hδ1 hr hs).2.2.2.2.2.1
  have h := ((hT.div hH hh.ne').neg).mul hD
  apply h.congr'
  filter_upwards [] with n
  simp only [actualSmoothHR,actualSmoothHS,Pi.div_apply]
  ring
#print axioms actual_smooth_slack_scalar_weighted_limits
end LiebFiniteSpinSewing
