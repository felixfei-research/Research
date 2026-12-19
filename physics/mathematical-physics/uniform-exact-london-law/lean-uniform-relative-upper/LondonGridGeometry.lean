import LondonWeightedCut
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Set Filter Finset Metric
open scoped BigOperators Topology
namespace LondonUniform
noncomputable section

def logBin (B t s : ℝ) : ℤ := ⌊Real.log s/B+t⌋

def binScale (B t : ℝ) (m : ℤ) : ℝ := Real.exp (B*((m:ℝ)-t))

theorem same_log_scale_window (B t s : ℝ) (hB : 0<B) (hs : 0<s) :
    binScale B t (logBin B t s) ≤ s ∧ s < Real.exp B * binScale B t (logBin B t s) := by
  set m := logBin B t s
  have hl : (m:ℝ) ≤ Real.log s/B+t := Int.floor_le _
  have hh : Real.log s/B+t < (m:ℝ)+1 := Int.lt_floor_add_one _
  unfold binScale
  constructor
  · rw [← Real.exp_log hs]
    apply Real.exp_le_exp.2
    have h' : (m:ℝ)-t ≤ Real.log s/B := by linarith
    nlinarith only [(le_div_iff₀ hB).1 h']
  · rw [← Real.exp_add,← Real.exp_log hs]
    apply Real.exp_lt_exp.2
    have h' : Real.log s/B < (m:ℝ)+1-t := by linarith
    nlinarith only [(div_lt_iff₀ hB).1 h']

theorem log_ratio_bound (s t Q r : ℝ) (hs : 0<s) (ht : 0<t)
    (hQ : 1≤Q) (hSr : s≤r) (hTr : t≤r) (hr : r≤Q*min s t) :
    |Real.log s-Real.log t|≤Real.log Q := by
  have hQp : 0<Q := zero_lt_one.trans_le hQ
  have hs₁ : s≤Q*t := hSr.trans (hr.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hQp.le))
  have ht₁ : t≤Q*s := hTr.trans (hr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hQp.le))
  have h1 := Real.log_le_log hs hs₁
  have h2 := Real.log_le_log ht ht₁
  rw [Real.log_mul hQp.ne' ht.ne'] at h1
  rw [Real.log_mul hQp.ne' hs.ne'] at h2
  rw [abs_le]
  constructor <;> linarith

theorem real_same_shifted_cell (L t a b : ℝ) (hL : 0<L)
    (h : ⌊a/L+t⌋=⌊b/L+t⌋) :
    |a-b| ≤ L := by
  have ha := Int.floor_le (a/L+t)
  have hb := Int.floor_le (b/L+t)
  have ha' := Int.lt_floor_add_one (a/L+t)
  have hb' := Int.lt_floor_add_one (b/L+t)
  rw [h] at ha ha'
  have h₁ : a/L-b/L≤1 := by linarith
  have h₂ : b/L-a/L≤1 := by linarith
  rw [← sub_div] at h₁ h₂
  have h₁' := (div_le_iff₀ hL).1 h₁
  have h₂' := (div_le_iff₀ hL).1 h₂
  rw [abs_le]
  constructor <;> linarith

theorem cubic_grid_same_cell_dist (L t : ℝ) (hL : 0<L) (x y : E3)
    (h : ∀ j:Fin 3, ⌊x j/L+t⌋=⌊y j/L+t⌋) :
    dist x y ≤ 3*L := by
  rw [EuclideanSpace.dist_eq]
  have hsum : (∑ i:Fin 3,dist (x i) (y i)^2) ≤ 3*L^2 := by
    calc
      _ ≤ ∑ _i:Fin 3,L^2 := by
        apply sum_le_sum
        intro i _
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (real_same_shifted_cell L t _ _ hL (h i)) _
      _ = _ := by norm_num
  apply Real.sqrt_le_iff.2
  exact ⟨by positivity,hsum.trans (by nlinarith [sq_nonneg L])⟩

#print axioms same_log_scale_window
#print axioms cubic_grid_same_cell_dist
end
end LondonUniform
