import SteklovStripProfileMinimum

/-!
Quantitative profile bounds for the exact finite-cell argument.  The
off-minimum gap avoids an inverse continuity or a Riemann-limit premise
in the width-rigidity argument; the two tail controls suffice.
-/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology

namespace SharpSteklov

def stripWidthGap (δ : ℝ) : ℝ :=
  min (cothReal (stripRootEven (1-δ))-stripAlpha)
    (min ((3/4-stripLossSlope)*δ) (5/4-stripAlpha))

private theorem stripRootEven_monoOn : MonotoneOn stripRootEven (Ioi 0) := by
  intro s hs t ht hst
  have hX := stripRootEven_spec hs
  have hY := stripRootEven_spec ht
  by_contra hn
  have h := evenDisp_strictMonoOn hY.1 hX.1 (lt_of_not_ge hn)
  rw [hY.2,hX.2] at h
  exact (not_lt_of_ge hst) h

private theorem stripRootEven_strictMonoOn : StrictMonoOn stripRootEven (Ioi 0) := by
  intro s hs t ht hst
  have h := stripRootEven_monoOn hs ht hst.le
  apply lt_of_le_of_ne h
  intro e
  have eq := congrArg evenDisp e
  rw [(stripRootEven_spec hs).2,(stripRootEven_spec ht).2] at eq
  exact hst.ne eq

theorem stripWidthGap_positive {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    0 < stripWidthGap δ := by
  have hs : 0 < 1-δ := sub_pos.mpr hδ₁
  have hX : stripRootEven (1-δ) < stripAlpha :=
    stripRootEven_strictMonoOn hs (show (1 : ℝ) ∈ Ioi 0 from Set.mem_Ioi.mpr one_pos) (by linarith)
  have h := cothReal_strictAntiOn (stripRootEven_spec hs).1 stripAlpha_positive hX
  rw [cothReal_stripAlpha] at h
  exact lt_min (sub_pos.mpr h)
    (lt_min (mul_pos (sub_pos.mpr stripLossSlope_lt) hδ) (sub_pos.mpr stripAlpha_lt_five_fourths))

theorem stripCountProfile_uniform_away_gap {δ s : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hs : 0 < s) (hAway : δ ≤ |s-1|) :
    stripAlpha+stripWidthGap δ ≤ stripCountProfile s := by
  let X := stripRootEven s
  let Y := stripRootOdd s
  have hX := stripRootEven_spec hs
  have he : stripCountProfile s = cothReal X+Y/s := by
    unfold stripCountProfile
    rw [add_div,stripRootEven_div_eq_coth hs]
  have hLeft : ∀ s' ≤ (1-δ), ∀ hs' : 0 < s', stripAlpha+stripWidthGap δ ≤ stripCountProfile s' := by
    intro s' hls hs'
    have ht : 0 < 1-δ := sub_pos.mpr hδ₁
    have hY' : stripRootOdd s'=0 := stripRootOdd_zero (by linarith)
    have hRoots : stripRootEven s' ≤ stripRootEven (1-δ) := stripRootEven_monoOn hs' ht hls
    have hC := cothReal_strictAntiOn.antitoneOn (stripRootEven_spec hs').1
      (stripRootEven_spec ht).1 hRoots
    have hg : stripWidthGap δ ≤ cothReal (stripRootEven (1-δ))-stripAlpha := min_le_left _ _
    unfold stripCountProfile
    rw [hY',add_zero,stripRootEven_div_eq_coth hs']
    linarith
  by_cases hR : s≤1
  · rw [abs_of_nonpos (sub_nonpos.mpr hR)] at hAway
    exact hLeft s (by linarith) hs
  · have hR' : 1<s := lt_of_not_ge hR
    rw [abs_of_nonneg (sub_nonneg.mpr hR'.le)] at hAway
    have hY := stripRootOdd_spec hR'
    have hYlow : s-1≤Y := by
      have h := oddDisp_le_self_add_one hY.1
      rw [hY.2] at h
      linarith
    by_cases hLarge : 4/3≤s
    · have hy : (1/4 : ℝ) ≤ Y/s := (le_div_iff₀ hs).mpr (by linarith)
      have hc : 1 < cothReal X := cothReal_gt_one hX.1
      have hg : stripWidthGap δ ≤ 5/4-stripAlpha :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [he]
      linarith
    · have haX : stripAlpha ≤ X := stripRootEven_monoOn (show (1 : ℝ) ∈ Ioi 0 from Set.mem_Ioi.mpr one_pos) hs hR'.le
      have hA : stripAlpha ∈ Ici stripAlpha := by simp
      have hAX : X ∈ Ici stripAlpha := Set.mem_Ici.mpr haX
      have hC := coth_evenDisp_combined_monotone hA hAX haX
      change cothReal stripAlpha+stripLossSlope*evenDisp stripAlpha ≤
        cothReal X+stripLossSlope*evenDisp X at hC
      rw [cothReal_stripAlpha,stripAlpha_solve,hX.2] at hC
      have h34 : (3/4 : ℝ)<1/s := (lt_div_iff₀ hs).mpr (by linarith [lt_of_not_ge hLarge])
      have hm : (3/4 : ℝ)*(s-1) ≤ Y/s := calc
        _ ≤ (1/s)*(s-1) := mul_le_mul_of_nonneg_right h34.le (sub_nonneg.mpr hR'.le)
        _ ≤ _ := by
          rw [div_eq_mul_inv,one_mul,mul_comm s⁻¹]
          exact mul_le_mul_of_nonneg_right hYlow (inv_nonneg.mpr hs.le)
      have hh : (3/4-stripLossSlope)*δ ≤ (3/4-stripLossSlope)*(s-1) :=
        mul_le_mul_of_nonneg_left hAway (sub_nonneg.mpr stripLossSlope_lt.le)
      have hg : stripWidthGap δ ≤ (3/4-stripLossSlope)*δ :=
        (min_le_right _ _).trans (min_le_left _ _)
      rw [he]
      nlinarith [hh,hg,hm,hC]

theorem stripCountProfile_large_lower {s : ℝ} (hs : 1 < s) :
    2-1/s ≤ stripCountProfile s := by
  have hp : 0<s := zero_lt_one.trans hs
  have hX := stripRootEven_spec hp
  have hY := stripRootOdd_spec hs
  have hC := cothReal_gt_one hX.1
  have hy : s-1≤stripRootOdd s := by
    have h := oddDisp_le_self_add_one hY.1
    rw [hY.2] at h
    linarith
  have hd := div_le_div_of_nonneg_right hy hp.le
  unfold stripCountProfile
  rw [add_div,stripRootEven_div_eq_coth hp]
  rw [sub_div,div_self hp.ne'] at hd
  linarith

theorem stripCountProfile_small_exceeds (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo 0 δ, B < stripCountProfile s := by
  let A := |B|+1
  have hA : 0 < A := by dsimp [A]; linarith [abs_nonneg B]
  have hN : {x : ℝ | Real.sinh x < 1/A} ∈ 𝓝 0 := by
    have he : ∀ᶠ x in 𝓝 (0 : ℝ), Real.sinh x < 1/A :=
      (Real.continuous_sinh.continuousAt (x := (0 : ℝ))).eventually
        (gt_mem_nhds (by rw [Real.sinh_zero]; exact div_pos zero_lt_one hA))
    exact he
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp hN
  let q := d/2
  have hq : 0 < q := by dsimp [q]; linarith
  have hb : q ∈ ball (0 : ℝ) d := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hq]
    dsimp [q]
    linarith
  have hS : Real.sinh q < 1/A := hBall hb
  have hAq : A < cothReal q := by
    apply (lt_div_iff₀ (Real.sinh_pos_iff.mpr hq)).mpr
    exact (by simpa only [mul_comm] using (lt_div_iff₀ hA).mp hS :
      A*Real.sinh q < 1).trans_le (Real.one_le_cosh q)
  have hD : 0 < evenDisp q := mul_pos hq (evenRatio_positive hq)
  refine ⟨min 1 (evenDisp q), lt_min zero_lt_one hD,?_⟩
  intro s hs
  have hε : s < evenDisp q := hs.2.trans_le (min_le_right _ _)
  have hY0 : s ≤ 1 := hs.2.le.trans (min_le_left _ _)
  have hx := stripRootEven_spec hs.1
  have hLt : stripRootEven s < q := by
    by_contra hn
    have h := evenDisp_strictMonoOn.monotoneOn hq hx.1 (le_of_not_gt hn)
    rw [hx.2] at h
    exact (not_le_of_gt hε) h
  have hB : B < A := by dsimp [A]; linarith [le_abs_self B]
  unfold stripCountProfile
  rw [stripRootOdd_zero (not_lt_of_ge hY0),add_zero,stripRootEven_div_eq_coth hs.1]
  exact hB.trans (hAq.trans (cothReal_strictAntiOn hx.1 hq hLt))

#print axioms stripCountProfile_uniform_away_gap
#print axioms stripCountProfile_small_exceeds

end SharpSteklov
