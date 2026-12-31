import FA1FFlatPivotCross
noncomputable section
open scoped BigOperators
namespace FA1FLine
attribute [local instance] Classical.propDecidable

def flatCenteredRaw {k : ℕ} (q : ℝ) (f : (Fin k→Bool)→ℝ) (m : ℝ) : ℝ :=
  weightedMean (productWeight (spinWeight q) k) (fun x=>if flatNonempty x then (f x-m)^2 else 0)

theorem flat_cross_split {k : ℕ} (q : ℝ) (f : (Fin (k+1)→Bool)→ℝ) :
    flatCrossRaw q f=(1-q)*weightedMean (productWeight (spinWeight q) k)
      (fun z=>if flatNonempty z then (f (Fin.cons true z)-f (Fin.cons false z))^2 else 0) := by
  unfold flatCrossRaw
  rw [weightedMean_pi_succ]
  unfold weightedMean
  rw [Fintype.sum_bool]
  simp [firstFalseFlip,spinWeight,flatNonempty_cons_true,flatNonempty_cons_false,toggle_cons_zero]

theorem flat_centered_split {k : ℕ} (q : ℝ) (f : (Fin (k+1)→Bool)→ℝ) (m : ℝ) :
    flatCenteredRaw q f m=q*weightedMean (productWeight (spinWeight q) k) (fun z=>(f (Fin.cons true z)-m)^2)+
      (1-q)*weightedMean (productWeight (spinWeight q) k)
        (fun z=>if flatNonempty z then (f (Fin.cons false z)-m)^2 else 0) := by
  unfold flatCenteredRaw
  rw [weightedMean_pi_succ]
  unfold weightedMean
  rw [Fintype.sum_bool]
  simp [spinWeight,flatNonempty_cons_true,flatNonempty_cons_false]

theorem flat_pivot_variance_raw {k : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (f : (Fin (k+1)→Bool)→ℝ) :
    flatCenteredRaw q f (weightedMean (productWeight (spinWeight q) k) (fun z=>f (Fin.cons true z)))≤
      2*weightedVariance (productWeight (spinWeight q) k) (fun z=>f (Fin.cons true z))+
      2*flatCrossRaw q f := by
  let π := productWeight (spinWeight q) k
  let a (z : Fin k→Bool) := f (Fin.cons true z)
  let b (z : Fin k→Bool) := f (Fin.cons false z)
  let m := weightedMean π a
  let V := weightedVariance π a
  let D := weightedMean π (fun z=>if flatNonempty z then (a z-b z)^2 else 0)
  have hπ := productWeight_nonneg _ (spinWeight_nonneg hq hQ) k
  have H : weightedMean π (fun z=>if flatNonempty z then (b z-m)^2 else 0) ≤2*D+2*V := by
    unfold D V weightedVariance
    change (∑ z,π z*(if flatNonempty z then (b z-m)^2 else 0)) ≤
      2*(∑ z,π z*(if flatNonempty z then (a z-b z)^2 else 0))+2*(∑ z,π z*(a z-m)^2)
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    by_cases H : flatNonempty z
    · rw [if_pos H,if_pos H]
      have E : (b z-m)^2≤2*(a z-b z)^2+2*(a z-m)^2 := by nlinarith [sq_nonneg (b z+m-2*a z)]
      have K := mul_le_mul_of_nonneg_left E (hπ z)
      convert K using 1 <;> ring
    · rw [if_neg H,if_neg H]
      simp only [mul_zero,zero_add]
      exact mul_nonneg (by norm_num) (mul_nonneg (hπ z) (sq_nonneg _))
  have V0 : 0≤V := Finset.sum_nonneg fun z _=>mul_nonneg (hπ z) (sq_nonneg _)
  rw [flat_centered_split,flat_cross_split]
  change q*V+(1-q)*weightedMean π (fun z=>if flatNonempty z then (b z-m)^2 else 0)≤2*V+2*((1-q)*D)
  have K := mul_le_mul_of_nonneg_left H (by linarith : 0≤1-q)
  have E := mul_nonneg hq V0
  linarith only [K,E]

#print axioms flat_pivot_variance_raw
end FA1FLine
