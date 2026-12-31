import FA1FRightmostDecomposition
noncomputable section
open scoped BigOperators
namespace FA1FLine

theorem coordDifference_bool_formula {k : ℕ} (q : ℝ)
    (i : Fin k) (f : (Fin k→Bool)→ℝ) (x : Fin k→Bool) :
    f x-coordAvg (spinWeight q) i f x =
      spinWeight q (!x i)*(f x-f (toggle i x)) := by
  unfold coordAvg toggle
  rw [Fintype.sum_bool]
  cases h:x i
  · have H : Function.update x i false=x := by rw [←h,Function.update_eq_self]
    simp [H,h,spinWeight];ring
  · have H : Function.update x i true=x := by rw [←h,Function.update_eq_self]
    simp [H,h,spinWeight];ring

theorem toggle_cons_zero {k : ℕ} (b : Bool) (z : Fin k→Bool) :
    toggle 0 (Fin.cons b z)=Fin.cons (!b) z := by simp [toggle,Fin.update_cons_zero]

theorem coordDifference_variance_bound {k : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (i : Fin k) (f : (Fin k→Bool)→ℝ) :
    prodNormSq (spinWeight q) (f-coordAvg (spinWeight q) i f) ≤
      weightedVariance (productWeight (spinWeight q) k) f := by
  let π := spinWeight q
  let m := weightedMean (productWeight π k) f
  let g := f-(fun _=>m)
  have K := coordDifference_contract π (spinWeight_nonneg hq hQ) (spinWeight_normalized q) i g
  have E : g-coordAvg π i g=f-coordAvg π i f := by
    unfold g
    rw [coordAvg_sub]
    have H : coordAvg π i (fun _=>m)=fun _=>m := by
      funext x
      simp [π,spinWeight,coordAvg,←Finset.sum_mul];ring
    rw [H];abel
  rw [E] at K
  exact K

theorem first_false_flip_variance {k : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (f : (Fin (k+1)→Bool)→ℝ) :
    q*weightedMean (productWeight (spinWeight q) (k+1))
      (fun x=>if x 0=false then (f (toggle 0 x)-f x)^2 else 0) ≤
      weightedVariance (productWeight (spinWeight q) (k+1)) f := by
  refine le_trans ?_ (coordDifference_variance_bound hq hQ 0 f)
  apply le_of_eq
  unfold prodNormSq
  rw [weightedMean_pi_succ,weightedMean_pi_succ]
  simp_rw [Pi.sub_apply,coordDifference_bool_formula,toggle_cons_zero,Fin.cons_zero]
  unfold weightedMean
  rw [Fintype.sum_bool,Fintype.sum_bool]
  simp [spinWeight,Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro z _;ring

#print axioms first_false_flip_variance
end FA1FLine
