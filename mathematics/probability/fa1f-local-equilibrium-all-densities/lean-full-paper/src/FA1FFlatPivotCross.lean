import FA1FFlatSliceEdges
noncomputable section
open scoped BigOperators
namespace FA1FLine
attribute [local instance] Classical.propDecidable

def firstFalseFlip {k : ℕ} (f : (Fin (k+1)→Bool)→ℝ) (x : Fin (k+1)→Bool) : ℝ :=
  if x 0=false then (f (toggle 0 x)-f x)^2 else 0

def flatCrossRaw {k : ℕ} (q : ℝ) (f : (Fin (k+1)→Bool)→ℝ) : ℝ :=
  weightedMean (productWeight (spinWeight q) (k+1))
    (fun x=>if flatNonempty x then firstFalseFlip f x else 0)

theorem rightmost_first_false_zero {k : ℕ} (f : (Fin (k+1)→Bool)→ℝ) (z : Fin 0→Bool) :
    firstFalseFlip f (rightmostState (k+1) 0 z)=0 := by simp [firstFalseFlip,rightmostState]

theorem rightmost_first_false_succ {k t : ℕ} (ht : t+1<k+1)
    (f : (Fin (k+1)→Bool)→ℝ) (z : Fin (t+1)→Bool) :
    firstFalseFlip f (rightmostState (k+1) (t+1) z)=
      firstFalseFlip (fun z=>f (rightmostState (k+1) (t+1) z)) z := by
  have E : Fin.castLE ht.le (0:Fin (t+1)) = (0:Fin (k+1)) := rfl
  unfold firstFalseFlip
  rw [←E,rightmostState_prefix,←rightmostState_toggle ht.le]

theorem rightmost_cross_variance_bound {k t : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (ht : t<k+1) (f : (Fin (k+1)→Bool)→ℝ) :
    q*weightedMean (productWeight (spinWeight q) t) (fun z=>firstFalseFlip f (rightmostState (k+1) t z))≤
      weightedVariance (productWeight (spinWeight q) t) (fun z=>f (rightmostState (k+1) t z)) := by
  cases t with
  | zero =>
    simp_rw [rightmost_first_false_zero]
    simp [weightedMean,weightedVariance,productWeight]
  | succ t =>
    simp_rw [rightmost_first_false_succ ht]
    exact first_false_flip_variance hq hQ (fun z=>f (rightmostState (k+1) (t+1) z))

theorem flat_cross_energy_bound {k : ℕ} {q C : ℝ} (hq : 0<q) (hQ : q<1) (hC : 0≤C)
    (H : ∀ k (f : (Fin k→Bool)→ℝ),
      weightedVariance (productWeight (spinWeight q) k) f≤C*∑ i,pinnedEdgeMean q f i)
    (f : (Fin (k+1)→Bool)→ℝ) :
    q*flatCrossRaw q f≤C*flatTotalRaw q f := by
  unfold flatCrossRaw flatTotalRaw
  rw [rightmost_decomposition,rightmost_decomposition,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum;intro t ht
  have ht' := Finset.mem_range.mp ht
  let w := q*(1-q)^(k+1-1-t)
  have w0 : 0≤w := mul_nonneg hq.le (pow_nonneg (by linarith) _)
  have K := rightmost_cross_variance_bound hq.le hQ.le ht' f
  have E := H t (fun z=>f (rightmostState (k+1) t z))
  have S := rightmost_slice_energy_bound hq.le hQ.le ht' f
  have T := K.trans (E.trans (mul_le_mul_of_nonneg_left S hC))
  change q*(w*weightedMean (productWeight (spinWeight q) t) (fun z=>firstFalseFlip f (rightmostState (k+1) t z))) ≤
      C*(w*weightedMean (productWeight (spinWeight q) t) (fun z=>∑ i,flatEdge f i (rightmostState (k+1) t z)))
  have L := mul_le_mul_of_nonneg_left T w0
  convert L using 1 <;> ring

theorem flatNonempty_cons_true {k : ℕ} (z : Fin k→Bool) : flatNonempty (Fin.cons true z) :=
  ⟨0,by simp⟩

theorem flatNonempty_cons_false {k : ℕ} (z : Fin k→Bool) :
    flatNonempty (Fin.cons false z)↔flatNonempty z := by
  constructor
  · rintro ⟨i,hi⟩
    refine Fin.cases ?_ (fun j=>?_) i hi
    · simp
    · intro h;exact ⟨j,by simpa using h⟩
  · rintro ⟨i,hi⟩;exact ⟨i.succ,by simpa using hi⟩

theorem flat_pivot_true_energy_bound {k : ℕ} {q C : ℝ} (hq : 0<q) (hQ : q<1) (hC : 0≤C)
    (H : ∀ k (f : (Fin k→Bool)→ℝ),
      weightedVariance (productWeight (spinWeight q) k) f≤C*∑ i,pinnedEdgeMean q f i)
    (f : (Fin (k+1)→Bool)→ℝ) :
    q*weightedVariance (productWeight (spinWeight q) k) (fun z=>f (Fin.cons true z))≤
      C*flatTotalRaw q f := by
  have L := pinned_left_uniform_gap H k (fun z=>f (Fin.cons true z))
  have S := consTrue_slice_energy_bound hq.le hQ.le f
  refine (mul_le_mul_of_nonneg_left (L.trans (mul_le_mul_of_nonneg_left S hC)) hq.le).trans ?_
  rw [mul_left_comm q C]
  apply mul_le_mul_of_nonneg_left _ hC
  unfold flatTotalRaw
  rw [weightedMean_pi_succ]
  conv_rhs=>unfold weightedMean
  rw [Fintype.sum_bool]
  simp_rw [spinWeight,flatNonempty_cons_true,flatNonempty_cons_false]
  have Z : 0≤weightedMean (productWeight (spinWeight q) k)
      (fun z=>if flatNonempty z then ∑ i,flatEdge f i (Fin.cons false z) else 0) := by
    apply Finset.sum_nonneg;intro z _
    apply mul_nonneg (productWeight_nonneg _ (spinWeight_nonneg hq.le hQ.le) _ z)
    change 0≤(if flatNonempty z then ∑ i,flatEdge f i (Fin.cons false z) else 0)
    split
    · exact Finset.sum_nonneg fun i _=>flatEdge_nonneg f i _
    · norm_num
  have K := mul_nonneg (show 0≤1-q by linarith) Z
  simpa [weightedMean,spinWeight] using (le_add_of_nonneg_right K :
    q*weightedMean (productWeight (spinWeight q) k) (fun z=>∑ i,flatEdge f i (Fin.cons true z)) ≤ _)

#print axioms flat_cross_energy_bound
#print axioms flat_pivot_true_energy_bound
end FA1FLine
