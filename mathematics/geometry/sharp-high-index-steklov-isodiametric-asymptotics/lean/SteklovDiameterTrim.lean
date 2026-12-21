import SteklovDiameterSlices

/-!
Quantitative concavity on a real normalized diameter.  The slope
inequalities are those of the actual graph sections, not a thickness
profile with supplied equicontinuity.
-/
noncomputable section
open Set Metric
open scoped NNReal

namespace SharpSteklov

private theorem concave_trim_slope_bound {f : ℝ → ℝ} {H ε x y : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hH : 0 ≤ H)
    (hB : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ f z ∧ f z ≤ H) (hε : 0 < ε)
    (hx : x ∈ Icc ε (1-ε)) (hy : y ∈ Icc ε (1-ε)) (hxy : x < y) :
    |f y-f x| ≤ (H/ε)*(y-x) := by
  have hx0 : 0 < x := hε.trans_le hx.1
  have hy1 : y < 1 := by linarith [hy.2]
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le,hxy.le.trans hy1.le⟩
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hx0.le.trans hxy.le,hy1.le⟩
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hUp := hf.slope_anti_adjacent h₀ hy' hx0 hxy
  have hLow := hf.slope_anti_adjacent hx' h₁ hxy hy1
  have hUp' : (f y-f x)/(y-x) ≤ H/ε := calc
    _ ≤ (f x-f 0)/(x-0) := hUp
    _ ≤ H/x := by
      rw [sub_zero]
      exact div_le_div_of_nonneg_right (by linarith [(hB x hx').2,(hB 0 h₀).1]) hx0.le
    _ ≤ _ := div_le_div_of_nonneg_left hH hε hx.1
  have hδ : ε ≤ 1-y := by linarith [hy.2]
  have hδp : 0 < 1-y := sub_pos.mpr hy1
  have hAux : H/(1-y) ≤ H/ε := div_le_div_of_nonneg_left hH hε hδ
  have hLow' : -(H/ε) ≤ (f y-f x)/(y-x) := calc
    _ ≤ -(H/(1-y)) := neg_le_neg hAux
    _ = -H/(1-y) := (neg_div _ _).symm
    _ ≤ (f 1-f y)/(1-y) := div_le_div_of_nonneg_right
      (by linarith [(hB 1 h₁).1,(hB y hy').2]) hδp.le
    _ ≤ _ := hLow
  have hY := sub_pos.mpr hxy
  refine abs_le.mpr ⟨?_,(div_le_iff₀ hY).mp hUp'⟩
  simpa only [neg_mul] using (le_div_iff₀ hY).mp hLow'

theorem nonnegative_concave_lipschitz_trim {f : ℝ → ℝ} {H ε : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hH : 0 ≤ H)
    (hB : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ f z ∧ f z ≤ H) (hε : 0 < ε) :
    LipschitzOnWith (Real.toNNReal (H/ε)) f (Icc ε (1-ε)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.coe_toNNReal _ (div_nonneg hH hε.le)]
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (f x) (f y),
      abs_of_nonpos (sub_nonpos.mpr hxy.le),neg_sub]
    exact concave_trim_slope_bound hf hH hB hε hx hy hxy
  · simp
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hyx.le)]
    exact concave_trim_slope_bound hf hH hB hε hy hx hyx

theorem nonnegative_concave_height_from_chords {w : ℝ → ℝ} {ε x x₀ : ℝ}
    (hw : ConcaveOn ℝ (Icc 0 1) w) (hZero : w 0=0) (hOne : w 1=0)
    (hW : 0 ≤ w x₀) (hε : 0 < ε)
    (hx : x ∈ Icc ε (1-ε)) (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    ε*w x₀ ≤ w x := by
  have h₀ : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hx0 := hε.trans_le hx.1
  have hx1 : x < 1 := by linarith [hx.2]
  by_cases h : x ≤ x₀
  · have hd := hx0.trans_le h
    let b := x/x₀
    have hb : 0 ≤ b := div_nonneg hx0.le hd.le
    have hb1 : b ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using h)
    have hac : (1-b) • w 0 + b • w x₀ ≤ w ((1-b) • (0 : ℝ) + b • x₀) :=
      hw.2 h₀ hx₀ (sub_nonneg.mpr hb1) hb (by ring)
    have e : b*x₀ = x := by
      change x/x₀*x₀ = x
      exact div_mul_cancel₀ x hd.ne'
    have hF : b*w x₀ ≤ w x := by simpa only [smul_eq_mul,hZero,mul_zero,zero_add,e] using hac
    have hbε : ε ≤ b := (le_div_iff₀ hd).mpr ((by nlinarith [mul_le_mul_of_nonneg_left hx₀.2 hε.le] :
      ε*x₀ ≤ ε).trans hx.1)
    exact (mul_le_mul_of_nonneg_right hbε hW).trans hF
  · have hd : 0 < 1-x₀ := sub_pos.mpr ((lt_of_not_ge h).trans hx1)
    let a := (1-x)/(1-x₀)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx1.le) hd.le
    have ha1 : a ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
    have hac : a • w x₀ + (1-a) • w 1 ≤ w (a • x₀ + (1-a) • (1 : ℝ)) :=
      hw.2 hx₀ h₁ ha (sub_nonneg.mpr ha1) (by ring)
    have e : a*x₀+(1-a)*(1 : ℝ)=x := by dsimp [a]; field_simp [hd.ne'] <;> ring
    have hF : a*w x₀ ≤ w x := by simpa only [smul_eq_mul,hOne,mul_zero,add_zero,e] using hac
    have haε : ε ≤ a := by
      apply (le_div_iff₀ hd).mpr
      have hle : ε*(1-x₀) ≤ ε*1 :=
        mul_le_mul_of_nonneg_left (by linarith [hx₀.1]) hε.le
      linarith [hx.2]
    exact (mul_le_mul_of_nonneg_right haε hW).trans hF

namespace DiameterAlignedBody

variable (K : DiameterAlignedBody)

theorem roof_nonnegative {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ K.roof x :=
  K.le_roof (K.segment_mem hx)

theorem floor_nonpositive {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : K.floor x ≤ 0 :=
  K.floor_le (K.segment_mem hx)

theorem width_trimmed_positive_and_lip (ε : ℝ) (hε : 0 < ε) :
    ∃ x₀ ∈ Icc (0 : ℝ) 1, 0 < K.width x₀ ∧
      (∀ x ∈ Icc (0 : ℝ) 1, K.width x ≤ K.width x₀) ∧
      (∀ x ∈ Icc ε (1-ε), ε*K.width x₀ ≤ K.width x) ∧
      LipschitzOnWith (Real.toNNReal (K.width x₀/ε)) K.roof (Icc ε (1-ε)) ∧
      LipschitzOnWith (Real.toNNReal (K.width x₀/ε)) (fun x => -K.floor x) (Icc ε (1-ε)) := by
  obtain ⟨x₀,hx₀,hW,hMax⟩ := K.positive_max_width
  refine ⟨x₀,hx₀,hW,hMax,?_,?_,?_⟩
  · intro x hx
    exact nonnegative_concave_height_from_chords K.width_concave K.width_endpoints.1
      K.width_endpoints.2 hW.le hε hx hx₀
  · apply nonnegative_concave_lipschitz_trim K.roof_concave hW.le _ hε
    intro x hx
    refine ⟨K.roof_nonnegative hx,?_⟩
    have e := hMax x hx
    dsimp [width] at e
    unfold width
    linarith [K.floor_nonpositive hx]
  · apply nonnegative_concave_lipschitz_trim K.floor_convex.neg hW.le _ hε
    intro x hx
    refine ⟨neg_nonneg.mpr (K.floor_nonpositive hx),?_⟩
    have e := hMax x hx
    dsimp [width] at e
    change -K.floor x ≤ K.roof x₀-K.floor x₀
    linarith [K.roof_nonnegative hx]

end DiameterAlignedBody

#print axioms DiameterAlignedBody.width_trimmed_positive_and_lip

end SharpSteklov
