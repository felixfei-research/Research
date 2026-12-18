import SylvesterTailWidth
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open Set MeasureTheory intervalIntegral
namespace SylvesterTriangle

theorem capRatio_increases {w : ℝ → ℝ} {H x y : ℝ}
    (hc : Continuous w) (hconc : ConcaveOn ℝ (Icc 0 H) w)
    (hn : ∀ t ∈ Icc 0 H, 0 ≤ w t)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyH : y ≤ H)
    (ha : 0 < capArea w H x) (hb : 0 < capArea w H y) :
    w x / Real.sqrt (capArea w H x) ≤ w y / Real.sqrt (capArea w H y) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · rfl
  have D := capRatioSquared_increases hc hconc hn hx hlt hyH
  have hp := Real.sqrt_pos.2 ha
  have hq := Real.sqrt_pos.2 hb
  apply (div_le_div_iff₀ hp hq).2
  have hx0 := hn x ⟨hx,hlt.le.trans hyH⟩
  have hy0 := hn y ⟨hx.trans hlt.le,hyH⟩
  have hs1 : 0 ≤ w x * Real.sqrt (capArea w H y) := mul_nonneg hx0 hq.le
  have hs2 : 0 ≤ w y * Real.sqrt (capArea w H x) := mul_nonneg hy0 hp.le
  rw [← Real.sq_sqrt ha.le, ← Real.sq_sqrt hb.le] at D
  have hh : (w x * Real.sqrt (capArea w H y))^2 ≤ (w y*Real.sqrt (capArea w H x))^2 := by
    convert D using 1 <;> ring
  by_contra h'
  have hgt := lt_of_not_ge h'
  nlinarith [mul_pos (sub_pos.mpr hgt) (show 0 < w x * Real.sqrt (capArea w H y) +
    w y * Real.sqrt (capArea w H x) by linarith)]

theorem tail_derivative {w : ℝ → ℝ} (hc : Continuous w) (H x : ℝ) :
    HasDerivAt (capArea w H) (-w x) x :=
  intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem equal_mass_bound {w : ℝ → ℝ} {H z : ℝ}
    (hc : Continuous w) (hconc : ConcaveOn ℝ (Icc 0 H) w)
    (hn : ∀ t ∈ Icc 0 H, 0 ≤ w t)
    (hz : 0 ≤ z) (hzH : z ≤ H)
    (ht : ∀ t ∈ Icc 0 z, 0 < capArea w H t)
    (hunit : capArea w H 0 = 1) :
    2*Real.sqrt (capArea w H z)*(1-Real.sqrt (capArea w H z)) ≤ z*w z := by
  let r (x : ℝ) := w x / Real.sqrt (capArea w H x)
  have hs (x : ℝ) (hx : x ∈ Icc 0 z) : Real.sqrt (capArea w H x) ≠ 0 :=
    (Real.sqrt_pos.2 (ht x hx)).ne'
  have hf : ContinuousOn r (Icc 0 z) := hc.continuousOn.div
    (Real.continuous_sqrt.comp ((show Differentiable ℝ (capArea w H) from fun x => (tail_derivative hc H x).differentiableAt).continuous)).continuousOn hs
  have hi : IntervalIntegrable r volume 0 z := hf.intervalIntegrable_of_Icc hz
  have hderiv (x : ℝ) (hx : x ∈ uIcc 0 z) :
      HasDerivAt (fun t => (-2:ℝ)*Real.sqrt (capArea w H t)) (r x) x := by
    rw [uIcc_of_le hz] at hx
    convert (((tail_derivative hc H x).sqrt (ht x hx).ne').const_mul (-2)) using 1
    dsimp [r]
    field_simp [hs x hx]
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
  rw [hunit,Real.sqrt_one] at hval
  have hcompare : (∫ x in 0..z, r x) ≤ ∫ _ in 0..z, r z := by
    apply intervalIntegral.integral_mono_on hz hi (continuous_const.intervalIntegrable _ _)
    intro x hx
    exact capRatio_increases hc hconc hn hx.1 hx.2 hzH
      (ht x hx) (ht z ⟨hz,le_rfl⟩)
  rw [hval,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hcompare
  have hpos := Real.sqrt_pos.2 (ht z ⟨hz,le_rfl⟩)
  dsimp [r] at hcompare
  have E : z*(w z/Real.sqrt (capArea w H z)) * Real.sqrt (capArea w H z) = z*w z := by
    field_simp
  have h := mul_le_mul_of_nonneg_right hcompare hpos.le
  rw [E] at h
  linarith
end SylvesterTriangle
