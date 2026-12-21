import SteklovActualThinScaledEventual
import SteklovActualThreeBlockMesh
import SteklovStripProfileGap

/-!
Index-zero compatible eventual local width rigidity for actual thin convex sequences saturating
the sharp upper slope.  A violation creates a fixed-length physical
middle interval of overcost. The two exterior intervals and this middle
one are meshed separately, with a single fixed mesh count, before sending
the literal physical negative index to infinity.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

namespace SharpSteklov
namespace DiameterAlignedBody

private theorem scaled_distortion_loss {u A d : ℝ} (hu : 0 ≤ u)
    (huM : u ≤ 208) (hA : A = 1+4*d) (hd : 0 ≤ d) :
    |u/A-u| ≤ 4*d*208 := by
  have hA1 : 1 ≤ A := by linarith
  have hAP : 0 < A := zero_lt_one.trans_le hA1
  have he : u/A-u = -(u*(4*d))/A := by
    apply (eq_div_iff hAP.ne').2
    rw [sub_mul, div_mul_cancel₀ u hAP.ne',hA]
    ring
  rw [he, neg_div,abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg hu (by positivity)) hAP.le)]
  have hDiv : u*(4*d)/A ≤ u*(4*d) := by
    apply (div_le_iff₀ hAP).2
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hA1 (mul_nonneg hu (by positivity))
  exact hDiv.trans (by
    rw [mul_comm (4*d) 208]
    exact mul_le_mul_of_nonneg_right huM (by positivity))

private theorem scaled_radius_budget (s M δ : ℝ) (hs : s ≠ 0) (hM : M ≠ 0) :
    (2*M/s)*(δ*s/(8*M)) = δ/4 := by
  field_simp [hs,hM] <;> ring

theorem actual_thin_convex_local_width_rigidity_of_eventual_index_cap
    (K : ℕ → DiameterAlignedBody) (t : ℕ → ℝ)
    (hT : ∀ᶠ n in atTop, 0 < t n)
    (hCap : ∀ᶠ n in atTop, (K n).ActualTrialIndexCap (t n) n)
    (hWidth : ∀ d : ℝ, 0 < d → ∀ᶠ n in atTop,
      ∀ x ∈ Icc (0 : ℝ) 1, (K n).width x ≤ d)
    (hRate : Tendsto (fun n : ℕ => t n/(n : ℝ)) atTop (𝓝 (Real.pi/stripAlpha)))
    {ε₀ δ₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀' : ε₀ < 1/2) (hδ₀ : 0 < δ₀) :
    ∀ᶠ n in atTop, ∀ x ∈ Icc ε₀ (1-ε₀),
      |(t n/2)*(K n).width x-1| < δ₀ := by
  let M : ℝ := 208
  let δ := min δ₀ (1/2 : ℝ)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ₁ : δ/2 < 1 := (div_le_div_of_nonneg_right (min_le_right δ₀ (1/2 : ℝ))
    (by norm_num)).trans_lt (by norm_num)
  let θ := ε₀/2
  have hθ : 0 < θ := div_pos hε₀ (by norm_num)
  let ρ := min (ε₀/4) (δ*θ/(8*M))
  have hρ : 0 < ρ := lt_min (div_pos hε₀ (by norm_num))
    (div_pos (mul_pos hδ hθ) (by norm_num [M]))
  have hρ₀ : ρ ≤ ε₀/4 := min_le_left _ _
  let g := stripWidthGap (δ/2)
  have hg : 0 < g := stripWidthGap_positive (div_pos hδ (by norm_num)) hδ₁
  let ε := min (ε₀/4) (ρ*g/(8*stripAlpha))
  have hε : 0 < ε := lt_min (div_pos hε₀ (by norm_num))
    (div_pos (mul_pos hρ hg) (mul_pos (by norm_num) stripAlpha_positive))
  have hεb : ε ≤ ε₀/4 := min_le_left _ _
  let η := min (1/4 : ℝ) (min (δ/(16*M)) (ρ*g/(16*stripAlpha)))
  have hη : 0 < η := lt_min (by norm_num)
    (lt_min (div_pos hδ (by norm_num [M]))
      (div_pos (mul_pos hρ hg) (mul_pos (by norm_num) stripAlpha_positive)))
  have hηHalf : η ≤ 1/2 := (min_le_left _ _).trans (by norm_num)
  have hηδ : η ≤ δ/(16*M) := (min_le_right _ _).trans (min_le_left _ _)
  have hηg : η ≤ ρ*g/(16*stripAlpha) := (min_le_right _ _).trans (min_le_right _ _)
  let A := 1+4*η
  have hA : 0 < A := by dsimp [A]; linarith
  let B := (1-2*ε)*stripAlpha+(2*ρ)*g
  have hBA : A*stripAlpha < B := by
    have eB := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<8) stripAlpha_positive)).mp
      (show ε ≤ ρ*g/(8*stripAlpha) from min_le_right _ _)
    have ηB := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<16) stripAlpha_positive)).mp hηg
    dsimp only [A,B]
    nlinarith only [eB,ηB,mul_pos hρ hg]
  have hB : 0 < B := (mul_pos hA stripAlpha_positive).trans hBA
  let c := Real.pi/stripAlpha
  let b := B/(A*Real.pi)
  have hb : 0 < b := div_pos hB (mul_pos hA Real.pi_pos)
  have hcB : 1/b < c := by
    have hR : 1/b = A*Real.pi/B := by
      dsimp only [b]
      rw [one_div,inv_div]
    rw [hR]
    dsimp only [c]
    apply (div_lt_div_iff₀ hB stripAlpha_positive).2
    calc
      _ = (A*stripAlpha)*Real.pi := by ring
      _ < B*Real.pi := mul_lt_mul_of_pos_right hBA Real.pi_pos
      _ = _ := by ring
  let c₀ := (1/b+c)/2
  have hc₀low : 1/b < c₀ := by dsimp only [c₀]; linarith
  have hc₀up : c₀ < c := by dsimp only [c₀]; linarith
  have hc₀b : 1 < c₀*b := (div_lt_iff₀ hb).mp hc₀low
  have hcEvt : ∀ᶠ n : ℕ in atTop, c₀ < t n/(n : ℝ) :=
    hRate.eventually (Ioi_mem_nhds hc₀up)
  have hPositiveN : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop _
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(η*ε^2))
  have hmP := (div_pos zero_lt_one (mul_pos hη (sq_pos_of_pos hε))).trans hm
  have hm0 : m ≠ 0 := by exact_mod_cast (ne_of_gt hmP)
  have hMesh : (1/(m : ℝ))/ε^2 ≤ η := by
    rw [div_div]
    apply (div_le_iff₀ (mul_pos hmP (sq_pos_of_pos hε))).2
    have h := (div_lt_iff₀ (mul_pos hη (sq_pos_of_pos hε))).mp hm
    exact h.le.trans_eq (by ring)
  obtain ⟨N,hN⟩ := exists_nat_gt ((6*(m : ℝ))/(c₀*b-1))
  have hEventuallyN : ∀ᶠ n : ℕ in atTop, N ≤ n := eventually_ge_atTop _
  have hThin := hWidth (ε*η/2) (div_pos (mul_pos hε hη) (by norm_num))
  have hMaxEvent := actual_thin_scaled_width_eventually_bounded_of_extremizing_eventual K t hT hCap hWidth hRate
  filter_upwards [hcEvt,hPositiveN,hEventuallyN,hThin,hMaxEvent,hT,hCap] with
      n hRateN hn hNn hThinN hMbound htn hCapn
  intro x hx
  by_contra hBad
  let u (y : ℝ) := (t n/2)*(K n).width y
  have hδBad : δ ≤ |u x-1| := (min_le_left _ _).trans (le_of_not_gt hBad)
  have hp : ε < x-ρ := by linarith [hx.1]
  have hq : x+ρ < 1-ε := by linarith [hx.2]
  have hxθ : x ∈ Icc θ (1-θ) := by
    dsimp only [θ]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨z,hz,hZ,_,hH,hF,hG⟩ := (K n).width_trimmed_positive_and_lip θ hθ
  have hMZ : (t n/2)*(K n).width z ≤ M := (hMbound z hz).le
  have hδrad : ρ ≤ δ*θ/(8*M) := min_le_right _ _
  have hRD : (2*M/θ)*ρ ≤ δ/4 := by
    have hpos : 0 ≤ 2*M/θ := div_nonneg (by norm_num [M]) hθ.le
    exact (mul_le_mul_of_nonneg_left hδrad hpos).trans_eq
      (scaled_radius_budget θ M δ hθ.ne' (by norm_num [M]))
  have hMiddle (y : ℝ) (hy : y ∈ Icc (x-ρ) (x+ρ)) :
      stripAlpha+g ≤ stripCountProfile ((t n/(1+4*η))*(K n).cellHalf y) := by
    have hyθ : y ∈ Icc θ (1-θ) := by
      dsimp only [θ]
      exact ⟨by linarith [hy.1,hx.1],by linarith [hy.2,hx.2]⟩
    have hy01 : y ∈ Icc (0 : ℝ) 1 := ⟨hθ.le.trans hyθ.1,by linarith [hyθ.2,hθ.le]⟩
    have hd : dist y x ≤ ρ := by
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have hv := (K n).width_variation_trim hθ hZ.le hF hG hyθ hxθ
    have hNear : |u y-u x| ≤ δ/4 := by
      calc
        _ = (t n/2)*|(K n).width y-(K n).width x| := by
          unfold u
          rw [← mul_sub,abs_mul,abs_of_pos (div_pos htn (by norm_num))]
        _ ≤ (t n/2)*((2*(K n).width z/θ)*dist y x) :=
          mul_le_mul_of_nonneg_left hv (div_nonneg htn.le (by norm_num))
        _ = (2*((t n/2)*(K n).width z)/θ)*dist y x := by ring
        _ ≤ (2*M/θ)*ρ :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMZ (by norm_num))
            hθ.le) hd dist_nonneg (div_nonneg (by norm_num [M]) hθ.le)
        _ ≤ _ := hRD
    have hu0 : 0 < u y := mul_pos (div_pos htn (by norm_num))
      ((mul_pos hθ hZ).trans_le (hH y hyθ))
    have huM : u y ≤ 208 := (hMbound y hy01).le
    let s := (t n/(1+4*η))*(K n).cellHalf y
    have hsE : s = u y/A := by
      dsimp only [s,u,A,DiameterAlignedBody.cellHalf]
      ring
    have hs : 0 < s := by
      rw [hsE]
      exact div_pos hu0 hA
    have hds : |s-u y| ≤ δ/4 := by
      rw [hsE]
      refine (scaled_distortion_loss hu0.le huM (rfl : A=1+4*η) hη.le).trans ?_
      dsimp only [M] at hηδ
      calc
        _ = η*(16*208)/4 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          ((le_div_iff₀ (by norm_num : (0:ℝ)<16*208)).mp hηδ) (by norm_num)
    have hAway : δ/2 ≤ |s-1| := by
      have hTri : |u x-1| ≤ |u y-u x|+|s-u y|+|s-1| := by
        have he : u x-1=(u x-u y)+((u y-s)+(s-1)) := by ring
        rw [he]
        have h1 := abs_add_le (u x-u y) ((u y-s)+(s-1))
        have h2 := abs_add_le (u y-s) (s-1)
        rw [abs_sub_comm (u x) (u y)] at h1
        rw [abs_sub_comm (u y) s] at h2
        linarith
      linarith
    exact stripCountProfile_uniform_away_gap (div_pos hδ (by norm_num)) hδ₁ hs hAway
  have hTN (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 2*(K n).width y/ε ≤ η := by
    apply (div_le_iff₀ hε).2
    exact (mul_le_mul_of_nonneg_left (hThinN y hy) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  obtain ⟨W,hFin,hRank,hAdm,hNeg,hAE⟩ := (K n).actual_convex_three_block_profile_excess
    hε hp (by linarith) hq hm0 hη.le hηHalf htn hMesh hTN hMiddle
  have hIndex : (Module.finrank ℝ W : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hCapn W hFin hAdm hNeg hAE
  have hCount := hRank.trans hIndex
  have hLen : x+ρ-(x-ρ) = 2*ρ := by ring
  rw [hLen] at hCount
  change (t n/A)/Real.pi*B-6*(m : ℝ) ≤ (n : ℝ) at hCount
  have hBF : (t n/A)/Real.pi*B = (t n)*b := by
    unfold b
    rw [← div_div]
    ring
  rw [hBF] at hCount
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
  have hcN : c₀*(n : ℝ) < t n := (lt_div_iff₀ hnR).mp hRateN
  have heN : (c₀*b-1)*(n : ℝ) ≤ 6*(m : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hcN.le hb.le
    nlinarith only [hCount,h]
  have hNR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have he' := (div_lt_iff₀ (sub_pos.mpr hc₀b)).mp hN
  have htR := mul_le_mul_of_nonneg_right hNR (sub_nonneg.mpr hc₀b.le)
  nlinarith only [he',htR,heN]

#print axioms actual_thin_convex_local_width_rigidity_of_eventual_index_cap

end DiameterAlignedBody
end SharpSteklov
