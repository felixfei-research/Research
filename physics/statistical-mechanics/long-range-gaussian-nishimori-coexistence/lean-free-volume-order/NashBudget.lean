import NashStep

noncomputable section
namespace NishimoriOrder
open Finset MeasureTheory
open scoped BigOperators ENNReal

theorem scaled_cross_budget {α β σ b l : ℝ}
    (hb : 0<b) (hl : 0<l) (hσ : 15/16≤σ) :
    Real.exp (-(2*β*l^2*σ^2)^2/(2*(l^2*(b*l)^α))) ≤
       Real.exp (-(β^2 * (l^(2-α)/b^α))) := by
  apply Real.exp_le_exp.mpr
  rw [Real.mul_rpow hb.le hl.le,Real.rpow_sub hl,Real.rpow_two]
  have hL : 0 < l^α := Real.rpow_pos_of_pos hl _
  have hB : 0 < b^α := Real.rpow_pos_of_pos hb _
  have hD : 0 < 2*(l^2*(b^α*l^α)) := by positivity
  have he : (-(2*β*l^2*σ^2)^2/(2*(l^2*(b^α*l^α)))) =
      -(2*σ^4)*(β^2*(l^2/l^α/b^α)) := by field_simp
  rw [he]
  have H : (1:ℝ)≤2*σ^4 := by
    have h := pow_le_pow_left₀ (show 0≤(15/16:ℝ) by norm_num) hσ 4
    norm_num at h
    linarith
  have hP : 0≤β^2*(l^2/l^α/b^α) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right H hP]

theorem cross_union_budget (k : ℕ) (E : ℝ)
    (h : neededTailLog k ≤ E) :
    (branching k : ℝ)^2 * Real.exp (-E) ≤ badProb (k+1)/2 := by
  have hB : (0:ℝ)<branching k := by exact_mod_cast branching_pos k
  rw [← Real.exp_log hB, ← Real.exp_nat_mul, ← Real.exp_add,
    badProb, ← Real.exp_log (by norm_num : (0:ℝ)<2), ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  unfold neededTailLog at h
  push_cast
  linarith

theorem pair_union_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {b : ℕ} (S : LocalEdge b → Set Ω) (q : ℝ≥0∞) (hq : ∀ e, μ (S e) ≤ q) :
    μ (⋃ e, S e) ≤ (b:ℝ≥0∞)^2*q := by
  classical
  have hc : Fintype.card (LocalEdge b) ≤ b^2 := by
    calc
      _ ≤ Fintype.card (Fin b × Fin b) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = b^2 := by simp [pow_two]
  refine (measure_iUnion_le S).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : LocalEdge b, q := Finset.sum_le_sum fun e _ => hq e
    _ = (Fintype.card (LocalEdge b):ℝ≥0∞)*q := by simp [nsmul_eq_mul]
    _ ≤ _ := by exact mul_le_mul_right' (by exact_mod_cast hc) _

#print axioms scaled_cross_budget
#print axioms cross_union_budget
#print axioms pair_union_bound
end NishimoriOrder
