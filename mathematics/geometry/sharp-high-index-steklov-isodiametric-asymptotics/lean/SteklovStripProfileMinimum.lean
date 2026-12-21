import SteklovStripDispersion

/-!
The actual scalar profile G of the mixed strip, with unique minimum at
the even frequency where the odd branch first opens. No inverse
differentiation is presumed: the derivative comparison is done directly
in the positive longitudinal frequency.
-/
noncomputable section
open Set

namespace SharpSteklov

def stripAlpha : ℝ := stripRootEven 1
def cothReal (x : ℝ) : ℝ := Real.cosh x / Real.sinh x

theorem stripAlpha_positive : 0 < stripAlpha := (stripRootEven_spec zero_lt_one).1
theorem stripAlpha_solve : evenDisp stripAlpha = 1 := (stripRootEven_spec zero_lt_one).2

theorem cothReal_eq_inv_evenRatio {x : ℝ} (hx : 0 < x) :
    cothReal x = (evenRatio x)⁻¹ := by
  rw [cothReal,evenRatio, inv_div]

theorem cothReal_gt_one {x : ℝ} (hx : 0 < x) : 1 < cothReal x :=
  (one_lt_div (Real.sinh_pos_iff.mpr hx)).2 (Real.sinh_lt_cosh x)

theorem cothReal_strictAntiOn : StrictAntiOn cothReal (Ioi 0) := by
  intro x hx y hy h
  rw [cothReal_eq_inv_evenRatio hx,cothReal_eq_inv_evenRatio hy,← one_div,← one_div]
  exact div_lt_div_of_pos_left zero_lt_one (evenRatio_positive hx) (evenRatio_strictMono h)

theorem cothReal_stripAlpha : cothReal stripAlpha = stripAlpha := by
  have hp := Real.sinh_pos_iff.mpr stripAlpha_positive
  have hc := Real.cosh_pos stripAlpha
  have hs : (stripAlpha*Real.sinh stripAlpha)/Real.cosh stripAlpha = 1 := by
    simpa only [evenDisp,evenRatio,mul_div_assoc] using stripAlpha_solve
  apply (div_eq_iff hp.ne').2
  simpa only [one_mul] using ((div_eq_iff hc.ne').mp hs).symm

theorem one_lt_stripAlpha : 1 < stripAlpha := by
  rw [← cothReal_stripAlpha]
  exact cothReal_gt_one stripAlpha_positive

private theorem exp_five_halves_gt_nine : 9 < Real.exp (5/2 : ℝ) := by
  have h : (5/4 : ℝ) ≤ Real.exp (1/4 : ℝ) := by
    convert Real.add_one_le_exp (1/4 : ℝ) using 1 <;> norm_num
  have he : Real.exp (5/2 : ℝ) = Real.exp (1/4 : ℝ)^10 := by
    have e : ((10 : ℕ) : ℝ) * (1/4 : ℝ) = 5/2 := by norm_num
    simpa only [e] using Real.exp_nat_mul (1/4 : ℝ) 10
  calc
    9 < (5/4 : ℝ)^10 := by norm_num
    _ ≤ Real.exp (1/4 : ℝ)^10 := pow_le_pow_left₀ (by norm_num) h 10
    _ = _ := he.symm

private theorem evenDisp_five_fourths_gt_one : 1 < evenDisp (5/4 : ℝ) := by
  let q : ℝ := 5/4
  have hE : 9 < Real.exp (2*q) := by dsimp [q]; convert exp_five_halves_gt_nine using 1 <;> norm_num
  have hS : Real.sinh q * Real.exp q = (Real.exp (2*q)-1)/2 := by
    calc
      _ = (Real.exp q*Real.exp q-Real.exp q*Real.exp (-q))/2 := by rw [Real.sinh_eq]; ring
      _ = _ := by rw [← Real.exp_add q q,← Real.exp_add q (-q),add_neg_cancel,Real.exp_zero,two_mul]
  have hC : Real.cosh q * Real.exp q = (Real.exp (2*q)+1)/2 := by
    calc
      _ = (Real.exp q*Real.exp q+Real.exp q*Real.exp (-q))/2 := by rw [Real.cosh_eq]; ring
      _ = _ := by rw [← Real.exp_add q q,← Real.exp_add q (-q),add_neg_cancel,Real.exp_zero,two_mul]
  change 1 < q * (Real.sinh q/Real.cosh q)
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ (Real.cosh_pos q)).2
  simp only [one_mul]
  apply (mul_lt_mul_iff_left₀ (Real.exp_pos q)).mp
  rw [mul_assoc,hC,hS]
  have hFinal : (Real.exp (2*q)+1)/2 < (5/4 : ℝ)*((Real.exp (2*q)-1)/2) := by
    apply sub_pos.mp
    have e : (5/4 : ℝ)*((Real.exp (2*q)-1)/2) - (Real.exp (2*q)+1)/2 =
      (Real.exp (2*q)-9)/8 := by ring
    rw [e]
    exact div_pos (sub_pos.mpr hE) (by norm_num)
  exact hFinal

theorem stripAlpha_lt_five_fourths : stripAlpha < 5/4 := by
  by_contra h
  have e : evenDisp (5/4 : ℝ) ≤ evenDisp stripAlpha :=
    evenDisp_strictMonoOn.monotoneOn (by norm_num) stripAlpha_positive (le_of_not_gt h)
  rw [stripAlpha_solve] at e
  exact (not_le_of_gt evenDisp_five_fourths_gt_one) e

theorem stripRootEven_div_eq_coth {s : ℝ} (hs : 0 < s) :
    stripRootEven s / s = cothReal (stripRootEven s) := by
  obtain ⟨hx,he⟩ := stripRootEven_spec hs
  have hf : stripRootEven s * Real.sinh (stripRootEven s) =
      s*Real.cosh (stripRootEven s) := by
    apply (div_eq_iff (Real.cosh_pos _).ne').mp
    simpa only [evenDisp,evenRatio,mul_div_assoc] using he
  unfold cothReal
  apply (div_eq_div_iff hs.ne' (Real.sinh_pos_iff.mpr hx).ne').2
  simpa only [mul_comm s] using hf

private theorem hasDerivAt_cothReal {x : ℝ} (hx : 0 < x) :
    HasDerivAt cothReal (-1/(Real.sinh x)^2) x := by
  have h := (Real.hasDerivAt_cosh x).fun_div (Real.hasDerivAt_sinh x) (Real.sinh_pos_iff.mpr hx).ne'
  have e : Real.sinh x*Real.sinh x-Real.cosh x*Real.cosh x = -1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  simpa only [e] using h

private theorem hasDerivAt_evenDisp (x : ℝ) :
    HasDerivAt evenDisp (evenRatio x + x*(1/Real.cosh x^2)) x := by
  simpa only [one_mul] using (hasDerivAt_id x).mul (hasDerivAt_evenRatio x)

def stripLossSlope : ℝ := stripAlpha*(stripAlpha^2-1)

theorem stripLossSlope_nonneg : 0 ≤ stripLossSlope := by
  unfold stripLossSlope
  apply mul_nonneg stripAlpha_positive.le
  have h := (sq_le_sq₀ (zero_le_one : (0 : ℝ) ≤ 1) stripAlpha_positive.le).mpr one_lt_stripAlpha.le
  have hOne : (1 : ℝ)^2 = 1 := by norm_num
  rw [hOne] at h
  exact sub_nonneg.mpr h

theorem stripLossSlope_lt : stripLossSlope < 3/4 := by
  have hp : 0 < stripAlpha^2-1 := by
    have h := (sq_lt_sq₀ (zero_le_one : (0 : ℝ) ≤ 1) stripAlpha_positive.le).mpr one_lt_stripAlpha
    have hOne : (1 : ℝ)^2 = 1 := by norm_num
    rw [hOne] at h
    exact sub_pos.mpr h
  have hSq : stripAlpha^2 ≤ (5/4:ℝ)^2 :=
    (sq_le_sq₀ stripAlpha_positive.le (by norm_num)).mpr stripAlpha_lt_five_fourths.le
  calc
    _ < (5/4 : ℝ)*(stripAlpha^2-1) :=
      mul_lt_mul_of_pos_right stripAlpha_lt_five_fourths hp
    _ ≤ (5/4 : ℝ)*((5/4 : ℝ)^2-1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hSq _) (by norm_num)
    _ < 3/4 := by norm_num

private theorem evenRatio_alpha : evenRatio stripAlpha = 1/stripAlpha := by
  apply (eq_div_iff stripAlpha_positive.ne').2
  rw [mul_comm]
  exact stripAlpha_solve

private theorem csch_sq_alpha : 1/(Real.sinh stripAlpha)^2 = stripAlpha^2-1 := by
  have he := cothReal_stripAlpha
  unfold cothReal at he
  have hsin := (Real.sinh_pos_iff.mpr stripAlpha_positive).ne'
  calc
    _ = (Real.cosh stripAlpha^2-Real.sinh stripAlpha^2)/Real.sinh stripAlpha^2 := by
      rw [Real.cosh_sq_sub_sinh_sq]
    _ = (Real.cosh stripAlpha/Real.sinh stripAlpha)^2-1 := by field_simp [hsin] <;> ring
    _ = _ := by rw [he]

theorem coth_evenDisp_combined_monotone :
    MonotoneOn (fun x : ℝ => cothReal x+stripLossSlope*evenDisp x) (Ici stripAlpha) := by
  let F (x : ℝ) := cothReal x+stripLossSlope*evenDisp x
  have hpos {x : ℝ} (hx : x ∈ Ici stripAlpha) : 0 < x := stripAlpha_positive.trans_le hx
  have hD {x : ℝ} (hx : x ∈ Ici stripAlpha) :
      HasDerivAt F (-1/Real.sinh x^2 + stripLossSlope*(evenRatio x+x*(1/Real.cosh x^2))) x :=
    (hasDerivAt_cothReal (hpos hx)).add ((hasDerivAt_evenDisp x).const_mul _)
  have hCA : ContinuousOn F (Ici stripAlpha) := by
    have hRaw : ContinuousOn cothReal (Ici stripAlpha) := Real.continuous_cosh.continuousOn.div
      Real.continuous_sinh.continuousOn (fun x hx => (Real.sinh_pos_iff.mpr (hpos hx)).ne')
    exact hRaw.add (continuous_const.mul (continuous_id.mul evenRatio_continuous)).continuousOn
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) hCA (fun x hx =>
    (hD (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hxi : x ∈ Ici stripAlpha := interior_subset hx
  have hsin : Real.sinh stripAlpha ≤ Real.sinh x := Real.sinh_strictMono.monotone hxi
  have hsa := Real.sinh_pos_iff.mpr stripAlpha_positive
  have hsx := Real.sinh_pos_iff.mpr (hpos hxi)
  have hi : 1/Real.sinh x^2 ≤ stripAlpha^2-1 := by
    rw [← csch_sq_alpha]
    exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hsa)
      ((sq_le_sq₀ hsa.le hsx.le).mpr hsin)
  have hEven : 1/stripAlpha ≤ evenRatio x+x*(1/Real.cosh x^2) := by
    rw [← evenRatio_alpha]
    have hx0 : 0 ≤ x := (hpos hxi).le
    exact (evenRatio_strictMono.monotone hxi).trans
      (le_add_of_nonneg_right (mul_nonneg hx0 (one_div_nonneg.mpr (sq_nonneg _))))
  have hWeight := mul_le_mul_of_nonneg_left hEven stripLossSlope_nonneg
  have hC : stripLossSlope*(1/stripAlpha) = stripAlpha^2-1 := by
    unfold stripLossSlope
    field_simp [stripAlpha_positive.ne'] <;> ring
  rw [hC] at hWeight
  rw [(hD hxi).deriv,neg_div]
  linarith

theorem stripCountProfile_at_one : stripCountProfile 1 = stripAlpha := by
  simp [stripCountProfile,stripAlpha,stripRootOdd_zero (by norm_num : ¬ (1 : ℝ) < 1)]

theorem stripCountProfile_strict_min {s : ℝ} (hs : 0 < s) (hNe : s ≠ 1) :
    stripAlpha < stripCountProfile s := by
  let X := stripRootEven s
  let Y := stripRootOdd s
  have hX := stripRootEven_spec hs
  have hForm : stripCountProfile s = cothReal X+Y/s := by
    unfold stripCountProfile
    rw [add_div,stripRootEven_div_eq_coth hs]
  rcases lt_or_gt_of_ne hNe with hLeft|hRight
  · have hLt : X < stripAlpha := by
      by_contra hn
      have h := evenDisp_strictMonoOn.monotoneOn stripAlpha_positive hX.1 (le_of_not_gt hn)
      rw [stripAlpha_solve,hX.2] at h
      exact (not_le_of_gt hLeft) h
    have hY : Y=0 := stripRootOdd_zero (not_lt_of_ge hLeft.le)
    rw [hForm,hY,zero_div,add_zero,← cothReal_stripAlpha]
    exact cothReal_strictAntiOn hX.1 stripAlpha_positive hLt
  · have hY := stripRootOdd_spec hRight
    have hYlow : s-1≤Y := by
      have h := oddDisp_le_self_add_one hY.1
      rw [hY.2] at h
      linarith
    by_cases hLarge : 4/3≤s
    · have hy : (1/4 : ℝ) ≤ Y/s := by
        apply (le_div_iff₀ hs).2
        linarith
      have hc : 1 < cothReal X := cothReal_gt_one hX.1
      rw [hForm]
      linarith [stripAlpha_lt_five_fourths,hy,hc]
    · have haX : stripAlpha ≤ X := by
        by_contra h
        have he := evenDisp_strictMonoOn hX.1 stripAlpha_positive (lt_of_not_ge h)
        rw [hX.2,stripAlpha_solve] at he
        exact (not_lt_of_ge hRight.le) he
      have hA : stripAlpha ∈ Ici stripAlpha := by simp
      have hAX : X ∈ Ici stripAlpha := Set.mem_Ici.mpr haX
      have hC := coth_evenDisp_combined_monotone hA hAX haX
      change cothReal stripAlpha + stripLossSlope*evenDisp stripAlpha ≤
        cothReal X + stripLossSlope*evenDisp X at hC
      rw [cothReal_stripAlpha,stripAlpha_solve,hX.2] at hC
      have hr : (3/4 : ℝ) < 1/s := (lt_div_iff₀ hs).mpr (by linarith [lt_of_not_ge hLarge])
      have hRate : stripLossSlope < 1/s := stripLossSlope_lt.trans hr
      have hPos := mul_lt_mul_of_pos_right hRate (sub_pos.mpr hRight)
      have hS : (1/s)*(s-1) ≤ Y/s := by
        rw [div_eq_mul_inv,one_mul,mul_comm s⁻¹]
        exact mul_le_mul_of_nonneg_right hYlow (inv_nonneg.mpr hs.le)
      rw [hForm]
      nlinarith [hPos.trans_le hS]

theorem stripCountProfile_min {s : ℝ} (hs : 0 < s) : stripAlpha ≤ stripCountProfile s := by
  by_cases h : s=1
  · simp [h,stripCountProfile_at_one]
  · exact (stripCountProfile_strict_min hs h).le

#print axioms stripCountProfile_strict_min

end SharpSteklov
