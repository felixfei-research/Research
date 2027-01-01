import RobinCapsuleUniformAxialTrial
import RobinCapsuleUpperTransfer
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2600000
theorem cap_upperB_limit (d:ℕ) (β q:ℝ) {m:ℝ} (hm:0<m) {ε:ℕ→ℝ} (ht:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun n=>capUpperB d (ε n) β q m) atTop (𝓝 (q/m)) := by
  have H1:=((tendsto_const_nhds (x:=(1:ℝ))).add ((ht.mul_const β).div_const (d+3))).mul_const q
  have H2:=((Real.continuous_exp.continuousAt.tendsto.comp (ht.mul_const β).neg).mul_const m)
  have H3: (Real.exp (-(0*β))*m)≠0:=mul_ne_zero (exp_pos _).ne' hm.ne'
  have H:=(H1.div H2 H3).add ((ht.const_mul 2).mul_const (β^3))
  simpa [capUpperB] using H
theorem cap_eventual_upper_limit (d k:ℕ) {D β:ℝ} (hD:0<D) (hβ:0≤β) {ε:ℕ→ℝ} (he:∀ n,0<ε n ∧ ε n<D/2)
    (ht:Tendsto ε atTop (𝓝 0)) {E:ℝ}
    (hE:robinEigenvalue (capIntervalBody (D/2) (by positivity)) (β*capBulk d/omegaCross d) k<E):
    ∀ᶠ n in atTop,robinEigenvalue (capsuleActualCentered d D (ε n) (he n).1 (he n).2) β k-capShift d (ε n) β<E := by
  let K:=capIntervalBody (D/2) (by positivity)
  let b:=β*capBulk d/omegaCross d
  let L:=robinEigenvalue K b k
  let ω:=omegaCross d
  have hω:0<ω:=cap_cross_volume_pos d
  have hb:0≤b:=div_nonneg (mul_nonneg hβ (cap_bulk_pos d).le) hω.le
  have hL:0≤L:=robin_eigenvalue_nonnegative K hb k
  have hE0:0<E:=hL.trans_lt hE
  let δ:ℝ:=min (1/4) ((E-L)/(4*(1+E)))
  have hδ:0<δ:=lt_min (by norm_num) (div_pos (sub_pos.mpr hE) (by positivity))
  have hδ1:δ≤1/4:=min_le_left _ _
  have hδE:δ*(1+E)≤(E-L)/4:=by
    have H:=mul_le_mul_of_nonneg_right (min_le_right (1/4) ((E-L)/(4*(1+E)))) (by positivity:0≤1+E)
    apply H.trans_eq
    field_simp
  let m:=ω*(1-2*δ)
  let q:=ω*(L+2*δ)
  have hm:0<m:=mul_pos hω (by linarith)
  have hq:0≤q:=mul_nonneg hω.le (by linarith)
  have hRatio:q/m<E:=by
    apply (div_lt_iff₀ hm).2
    unfold q m
    have H:L+2*δ<E*(1-2*δ):=by nlinarith only [hδE,hE]
    have H':=mul_lt_mul_of_pos_left H hω
    linarith
  obtain ⟨f,hf,hM,hQ⟩:=robin_smooth_trial_exists K hb k hδ (by linarith)
  have H:=cap_uniform_axial_trial d (β:=β) hD he ht hf (mul_pos hω hδ)
  dsimp only at H
  have hη:∀ᶠ n in atTop,ε n*β≤1:=((ht.mul_const β).eventually (gt_mem_nhds (show 0*β<1 by simp))).mono fun _ hn=>hn.le
  have hU:∀ᶠ n in atTop,capUpperB d (ε n) β q m<E:=(cap_upperB_limit d β q hm ht).eventually (gt_mem_nhds hRatio)
  filter_upwards [H,hη,hU] with n hn hη' hU'
  let g:=fun i=>capProfileLift d (f i)
  have hg (i:Fin (k+1)):ContDiff ℝ 1 (g i):=cap_profile_lift_smooth d (hf i)
  have hM' (x:Fin (k+1)→ℝ):m*coefficientEnergy x≤capNormMass d D (ε n) (smoothCombination g x):=by
    have H1:=(abs_le.mp (hn x).1).1
    have H2:=hM x
    rw [H1_smooth_combination _ hf x] at H2
    have H3:=mul_le_mul_of_nonneg_left H2 hω.le
    change -(ω*δ*coefficientEnergy x)≤capNormMass d D (ε n) (smoothCombination g x)-ω*‖H1Mass K.region (∑ i,x i•H1SmoothValue K.region (f i) (hf i))‖^2 at H1
    unfold m
    nlinarith only [H1,H3]
  have hQ' (x:Fin (k+1)→ℝ):capNormForm d D (ε n) β (smoothCombination g x)≤q*coefficientEnergy x:=by
    have H1:=(abs_le.mp (hn x).2).2
    have H2:=hQ x
    rw [H1_smooth_combination _ hf x] at H2
    have H3:=mul_le_mul_of_nonneg_left H2 hω.le
    change capNormForm d D (ε n) β (smoothCombination g x)-ω*robinActualQ K b (∑ i,x i•H1SmoothValue K.region (f i) (hf i))≤ω*δ*coefficientEnergy x at H1
    unfold q
    nlinarith only [H1,H3]
  exact (cap_actual_upper_transfer d k (he n).1 (he n).2 hβ hη' hm hq hg hM' hQ').trans_lt hU'
#print axioms cap_upperB_limit
#print axioms cap_eventual_upper_limit
end RobinFull
