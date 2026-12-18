import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set MeasureTheory intervalIntegral
namespace SylvesterTriangle

def capArea (w : ℝ → ℝ) (H z : ℝ) := ∫ x in z..H, w x

theorem affine_cap (v d a b : ℝ) :
    (∫ t in a..b, v - d * (t-a)) = v*(b-a) - d*(b-a)^2/2 := by
  have E : (fun t : ℝ => v - d * (t-a)) = fun t => (v+d*a)-d*t := by
    ext t; ring
  rw [E, intervalIntegral.integral_sub, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  · simp [smul_eq_mul]; ring
  · exact continuous_const.intervalIntegrable _ _
  · exact (continuous_const.mul continuous_id).intervalIntegrable _ _

theorem falling_secant_tail_bound {w : ℝ → ℝ} {H x y : ℝ}
    (hc : Continuous w) (hconc : ConcaveOn ℝ (Icc 0 H) w)
    (hn : ∀ t ∈ Icc 0 H, 0 ≤ w t)
    (hx : 0 ≤ x) (hxy : x < y) (hyH : y ≤ H) (hfall : w y < w x) :
    capArea w H y ≤ (w y)^2 / (2*((w x-w y)/(y-x))) := by
  let d := (w x-w y)/(y-x)
  have hd : 0 < d := div_pos (sub_pos.mpr hfall) (sub_pos.mpr hxy)
  have hline : ∀ t ∈ Icc y H, w t ≤ w y - d*(t-y) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with he | hl
    · subst t; simp
    · have hs := hconc.slope_anti_adjacent
          (show x ∈ Icc 0 H from ⟨hx, hxy.le.trans hyH⟩)
          (show t ∈ Icc 0 H from ⟨hx.trans (hxy.le.trans hl.le), ht.2⟩) hxy hl
      have negD : (w y - w x)/(y-x) = -d := by dsimp [d]; ring
      rw [negD] at hs
      have hh := (div_le_iff₀ (sub_pos.mpr hl)).mp hs
      linarith
  have HP := hline H ⟨hyH, le_rfl⟩
  have HN := hn H ⟨hx.trans (hxy.le.trans hyH), le_rfl⟩
  calc
    capArea w H y ≤ ∫ t in y..H, w y - d*(t-y) :=
      intervalIntegral.integral_mono_on hyH (hc.intervalIntegrable _ _)
        ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _) hline
    _ = w y*(H-y) - d*(H-y)^2/2 := affine_cap _ _ _ _
    _ ≤ (w y)^2 / (2*d) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg (w y-d*(H-y))]

theorem concave_width_chord {w : ℝ → ℝ} {H x y : ℝ}
    (hconc : ConcaveOn ℝ (Icc 0 H) w)
    (hx : 0 ≤ x) (hxy : x < y) (hyH : y ≤ H) :
    ∀ t ∈ Icc x y, w x - ((w x-w y)/(y-x))*(t-x) ≤ w t := by
  intro t ht
  have hD : 0 < y-x := sub_pos.mpr hxy
  have h := hconc.2 (show x ∈ Icc 0 H from ⟨hx,hxy.le.trans hyH⟩)
    (show y ∈ Icc 0 H from ⟨hx.trans hxy.le,hyH⟩)
    (div_nonneg (sub_nonneg.mpr ht.2) hD.le)
    (div_nonneg (sub_nonneg.mpr ht.1) hD.le)
    (show (y-t)/(y-x) + (t-x)/(y-x) = 1 by field_simp <;> ring)
  simp only [smul_eq_mul] at h
  have e1 : (y-t)/(y-x)*x + (t-x)/(y-x)*y = t := by field_simp <;> ring
  rw [e1] at h
  convert h using 1
  field_simp
  ring

theorem capRatioSquared_increases {w : ℝ → ℝ} {H x y : ℝ}
    (hc : Continuous w) (hconc : ConcaveOn ℝ (Icc 0 H) w)
    (hn : ∀ t ∈ Icc 0 H, 0 ≤ w t)
    (hx : 0 ≤ x) (hxy : x < y) (hyH : y ≤ H) :
    (w x)^2 * capArea w H y ≤ (w y)^2 * capArea w H x := by
  have hIA (a b : ℝ) : IntervalIntegrable w volume a b := hc.intervalIntegrable _ _
  have hxyarea : 0 ≤ ∫ t in x..y, w t :=
    intervalIntegral.integral_nonneg hxy.le (fun t ht => hn t ⟨hx.trans ht.1,ht.2.trans hyH⟩)
  have hyarea : 0 ≤ capArea w H y :=
    intervalIntegral.integral_nonneg hyH (fun t ht => hn t ⟨hx.trans (hxy.le.trans ht.1),ht.2⟩)
  have he : capArea w H y + (∫ t in x..y, w t) = capArea w H x := by
    unfold capArea
    rw [add_comm, integral_add_adjacent_intervals (hIA x y) (hIA y H)]
  by_cases h : w x ≤ w y
  · have hx0 := hn x ⟨hx,hxy.le.trans hyH⟩
    have hw : (w x)^2 ≤ (w y)^2 := by nlinarith
    calc
      _ ≤ (w y)^2 * capArea w H y := mul_le_mul_of_nonneg_right hw hyarea
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  · have hfall := lt_of_not_ge h
    let d := (w x-w y)/(y-x)
    have hd : 0 < d := div_pos (sub_pos.mpr hfall) (sub_pos.mpr hxy)
    have ht := falling_secant_tail_bound hc hconc hn hx hxy hyH hfall
    change capArea w H y ≤ (w y)^2/(2*d) at ht
    have hmod : (∫ t in x..y, w x-d*(t-x)) ≤ ∫ t in x..y,w t :=
      intervalIntegral.integral_mono_on hxy.le
        ((continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)
        (hIA x y) (concave_width_chord hconc hx hxy hyH)
    rw [affine_cap] at hmod
    have hdc : d*(y-x) = w x-w y := by
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hxy))
    have hexp : 2*d*(w x*(y-x) - d*(y-x)^2/2) = (w x)^2-(w y)^2 := by
      calc
        _ = 2*w x*(d*(y-x))-(d*(y-x))^2 := by ring
        _ = _ := by rw [hdc]; ring
    have ht' := (le_div_iff₀ (show 0 < 2*d by positivity)).mp ht
    have hc' := mul_le_mul_of_nonneg_left hmod (show 0 ≤ 2*d by positivity)
    rw [hexp] at hc'
    calc
      _ = (w y)^2*capArea w H y + ((w x)^2-(w y)^2)*capArea w H y := by ring
      _ ≤ (w y)^2*capArea w H y + (2*d*(∫ t in x..y, w t))*capArea w H y :=
        add_le_add_left (mul_le_mul_of_nonneg_right hc' hyarea) _
      _ = (w y)^2*capArea w H y + (capArea w H y*(2*d))*(∫ t in x..y, w t) := by ring
      _ ≤ (w y)^2*capArea w H y + (w y)^2*(∫ t in x..y,w t) :=
        add_le_add_left (mul_le_mul_of_nonneg_right ht' hxyarea) _
      _ = _ := by rw [←mul_add,he]

end SylvesterTriangle
