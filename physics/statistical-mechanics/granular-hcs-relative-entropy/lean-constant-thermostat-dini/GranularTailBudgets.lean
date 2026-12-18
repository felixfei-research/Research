import GranularScaledFiller

open Set Metric Filter MeasureTheory
open scoped Topology
namespace GranularLocal
set_option maxHeartbeats 400000 in
theorem exact_tail_budgets {lam K gain b0 H Z : ℝ} (hlam : 0<lam) (hK : 0≤K)
    (hGain : 0<gain) (hb0 : 0<b0) (hH : 0≤H) (hZ : 0≤Z)
    (hCold : 5*K*Z≤gain*b0/8)
    (p G Gtail : ℝ→Vel→ℝ) (b : Vel→ℝ) (L : ℝ→ℝ)
    (hb : ThirdMomentProfile b) (hbN : ∀ v,0≤b v)
    (hp : ∀ᶠ R : ℝ in atTop, ThirdMomentProfile (p R) ∧ (∀ v,0≤p R v) ∧
        (∀ v,p R v≠0 → ‖v‖≤R+1) ∧ (∫ v,p R v)=Real.exp (-lam*R))
    (hG : ∀ᶠ R : ℝ in atTop, weightedNorm volume (G R)≤H ∧ weightedNorm volume (Gtail R)≤Z)
    (hL : Tendsto (fun R => L R/hotScale lam R) atTop (𝓝 0)) :
    ∀ᶠ R : ℝ in atTop,
    K*weightedNorm volume (Gtail R)*weightedNorm volume (p R) ≤ gain*b0*hotScale lam R/8 ∧
    K*weightedNorm volume (G R)*weightedNorm volume (exactFiller lam R b) ≤ gain*b0*hotScale lam R/8 ∧
    K*(weightedNorm volume (p R+exactFiller lam R b))^2/2 ≤ gain*b0*hotScale lam R/8 ∧
    L R ≤ gain*b0*hotScale lam R/8 := by
  have hgoal : 0<gain*b0/8 := by positivity
  have hFill := exactFiller_weight_ratio lam hlam b hb hbN
  have hFillSmall := (show Tendsto (fun R => (K*H)*(weightedNorm volume (exactFiller lam R b)/hotScale lam R)) atTop (𝓝 0) from by simpa using hFill.const_mul (K*H)).eventually_lt_const hgoal
  have hFillS := hFill.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  have hSsmall : ∀ᶠ R : ℝ in atTop, 18*K*hotScale lam R<gain*b0/8 := by
    exact ((hotScale_tends_zero hlam).const_mul (18*K)).eventually_lt_const (by simpa using hgoal)
  filter_upwards [eventually_ge_atTop (1:ℝ),hp,hG,hFillSmall,hFillS,hSsmall,
    hL.eventually_lt_const hgoal] with R hR hpR hGR hfs hfs' hs' hLR
  let S := hotScale lam R
  let F := exactFiller lam R b
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hS : 0<S := by unfold S hotScale; positivity
  obtain ⟨hp, hpN,hpSupp,hpm⟩ := hpR
  have hpn := hot_core_weight hR hp hpN hpSupp hpm
  have hFort : ThirdMomentProfile F := (hb.dilate _ hR0).smul _
  have hsum := weighted_add_bound hp hFort
  have hfn : weightedNorm volume F≤S := by
    exact (div_lt_iff₀ hS).mp hfs' |>.le.trans_eq (one_mul S)
  have hP : weightedNorm volume (p R+F)≤6*S := by
    change weightedNorm volume (p R+F)≤_ at hsum
    change weightedNorm volume (p R)≤5*S at hpn
    linarith only [hsum,hfn,hpn]
  have hFar := mul_le_mul (mul_le_mul_of_nonneg_left hGR.2 hK) hpn
    (weighted_norm_nonneg volume (p R)) (mul_nonneg hK hZ)
  have hFar' := mul_le_mul_of_nonneg_right hCold hS.le
  have hNear := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGR.1 hK) (weighted_norm_nonneg volume F)
  have hFill' : K*H*weightedNorm volume F ≤ (gain*b0/8)*S := by
    have hh : K*H*(weightedNorm volume F/S)<gain*b0/8 := hfs
    rw [← mul_div_assoc] at hh
    exact ((div_lt_iff₀ hS).mp hh).le
  have hSelf := pow_le_pow_left₀ (weighted_norm_nonneg volume _) hP 2
  have hSelf' := mul_le_mul_of_nonneg_left hSelf (show 0≤K/2 by positivity)
  have hSelf'' := mul_le_mul_of_nonneg_right hs'.le hS.le
  have hLR' := ((div_lt_iff₀ hS).mp hLR).le
  refine ⟨?_,?_,?_,?_⟩
  · change K*weightedNorm volume (Gtail R)*weightedNorm volume (p R)≤gain*b0*S/8
    change K*weightedNorm volume (Gtail R)*weightedNorm volume (p R)≤K*Z*(5*S) at hFar
    nlinarith only [hFar,hFar']
  · change K*weightedNorm volume (G R)*weightedNorm volume F≤gain*b0*S/8
    exact hNear.trans (hFill'.trans_eq (by ring))
  · change K*weightedNorm volume (p R+F)^2/2≤gain*b0*S/8
    change 18*K*S*S≤(gain*b0/8)*S at hSelf''
    nlinarith only [hSelf',hSelf'']
  · exact hLR'.trans_eq (by ring)

end GranularLocal
