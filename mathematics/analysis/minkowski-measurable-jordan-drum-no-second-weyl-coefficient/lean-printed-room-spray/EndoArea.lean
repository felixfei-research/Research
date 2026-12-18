import EndoRectangle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Set MeasureTheory
noncomputable section
namespace EndoSpray

theorem quarter_circle : (∫ x in (0:ℝ)..1, Real.sqrt (1-x^2)) = Real.pi/4 := by
  let g := fun x : ℝ => Real.sqrt (1-x^2)
  have hc : Continuous g := by fun_prop
  have he : (∫ x in (-1:ℝ)..0, g x) = ∫ x in (0:ℝ)..1, g x := by
    have H := intervalIntegral.integral_comp_neg (f:=g) (a:=0) (b:=1)
    simpa [g] using H.symm
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) (-1) 0) (hc.intervalIntegrable 0 1)
  rw [he] at h
  change _ = (∫ x in (-1:ℝ)..1, Real.sqrt (1-x^2)) at h
  rw [integral_sqrt_one_sub_sq] at h
  linarith only [h]

theorem width_integral {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) :
    (∫ x in (0:ℝ)..(Real.sqrt v/a), width a v x) = Real.pi*v/(4*a) := by
  obtain rfl | hv := hv.eq_or_lt
  · simp
  let r := Real.sqrt v
  have hr : 0 < r := Real.sqrt_pos.2 hv
  let L := r/a
  have hL : 0 < L := div_pos hr ha
  have he (x : ℝ) : width a v x = r * Real.sqrt (1-(x/L)^2) := by
    have hq : v-(a*x)^2 = v*(1-(x/L)^2) := by
      have hs : r^2 = v := Real.sq_sqrt hv.le
      rw [← hs]
      dsimp [L]
      field_simp
    rw [width,hq,Real.sqrt_mul hv.le]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  change r*(∫ x in (0:ℝ)..L, Real.sqrt (1-(x/L)^2)) = _
  rw [intervalIntegral.integral_comp_div (f:=fun x : ℝ => Real.sqrt (1-x^2)) hL.ne',
    zero_div,div_self hL.ne',quarter_circle,smul_eq_mul]
  have hrv : r^2 = v := Real.sq_sqrt hv.le
  rw [← hrv]
  dsimp [L]
  ring

theorem actual_rect_remainder {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v) :
    0 ≤ Real.pi*v/(4*a*b) - rectCount a b v ∧
    Real.pi*v/(4*a*b) - rectCount a b v ≤ Real.sqrt v/b + Real.sqrt v/a := by
  have H := rectCount_area_bounds ha hb hv
  dsimp only at H
  rw [width_integral ha hv, div_div] at H
  exact ⟨sub_nonneg.mpr H.1,H.2⟩
#print axioms actual_rect_remainder
