import FA1FFirstCoordinateVariance
noncomputable section
open scoped BigOperators
namespace FA1FLine
attribute [local instance] Classical.propDecidable

def flatEdge {k : ℕ} (f : (Fin k→Bool)→ℝ) (i : Fin k) (x : Fin k→Bool) : ℝ :=
  if flatEnabled i x then (f (toggle i x)-f x)^2 else 0

theorem flatEdge_nonneg {k : ℕ} (f : (Fin k→Bool)→ℝ) (i : Fin k) (x : Fin k→Bool) :
    0≤flatEdge f i x := by unfold flatEdge;split <;> positivity

def flatTotalRaw {k : ℕ} (q : ℝ) (f : (Fin k→Bool)→ℝ) : ℝ :=
  weightedMean (productWeight (spinWeight q) k)
    (fun x=>if flatNonempty x then ∑ i,flatEdge f i x else 0)

theorem flatTotalRaw_nonneg {k : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (f : (Fin k→Bool)→ℝ) : 0≤flatTotalRaw q f := by
  apply Finset.sum_nonneg;intro x _
  apply mul_nonneg (productWeight_nonneg _ (spinWeight_nonneg hq hQ) _ x)
  change 0≤(if flatNonempty x then ∑ i,flatEdge f i x else 0)
  split
  · exact Finset.sum_nonneg fun i _=>flatEdge_nonneg f i x
  · norm_num

theorem rightmostState_prefix {k t : ℕ} (ht : t≤k) (z : Fin t→Bool) (i : Fin t) :
    rightmostState k t z (Fin.castLE ht i)=z i := by simp [rightmostState,i.isLt]

theorem rightmostState_toggle {k t : ℕ} (ht : t≤k) (z : Fin t→Bool) (i : Fin t) :
    rightmostState k t (toggle i z) = toggle (Fin.castLE ht i) (rightmostState k t z) := by
  funext a
  by_cases H : a=Fin.castLE ht i
  · subst a
    simp [rightmostState_prefix, toggle]
    <;> simp [rightmostState,i.isLt]
  · simp only [toggle,Function.update_of_ne H]
    unfold rightmostState
    split
    · rename_i h
      have hne : (⟨a.val,h⟩:Fin t)≠i := fun E=>H (Fin.ext (congrArg (fun x : Fin t=>x.val) E))
      simp [toggle,hne]
    · rfl

theorem rightmostState_gate {k t : ℕ} (ht : t<k) (z : Fin t→Bool) (i : Fin t) :
    pinnedRightEnabled i z→flatEnabled (Fin.castLE ht.le i) (rightmostState k t z) := by
  rintro (h|⟨j,hj,hz⟩)
  · exact ⟨⟨t,ht⟩,Or.inr h,rightmostState_vacancy ht z⟩
  · exact ⟨Fin.castLE ht.le j,Or.inr hj.symm,by rwa [rightmostState_prefix]⟩

theorem rightmostState_edge_bound {k t : ℕ} (ht : t<k) (f : (Fin k→Bool)→ℝ)
    (z : Fin t→Bool) (i : Fin t) :
    pinnedRightEdge (fun z=>f (rightmostState k t z)) i z≤
      flatEdge f (Fin.castLE ht.le i) (rightmostState k t z) := by
  unfold pinnedRightEdge
  split
  · rename_i h
    rw [flatEdge,if_pos (rightmostState_gate ht z i h)]
    change (f (rightmostState k t (toggle i z))-f (rightmostState k t z))^2≤_
    rw [rightmostState_toggle ht.le z i]
  · exact flatEdge_nonneg f _ _

theorem consTrue_toggle {k : ℕ} (z : Fin k→Bool) (i : Fin k) :
    Fin.cons true (toggle i z) = toggle i.succ (Fin.cons true z) := by
  simp [toggle,Fin.cons_update]

theorem consTrue_gate {k : ℕ} (z : Fin k→Bool) (i : Fin k) :
    pinnedLeftEnabled i z→flatEnabled i.succ (Fin.cons true z) := by
  rintro (h|⟨j,hj,hz⟩)
  · exact ⟨0,Or.inl (by simpa using h),by simp⟩
  · refine ⟨j.succ,Or.inl ?_,by simpa using hz⟩
    change j.val+1+1=i.val+1
    omega

theorem consTrue_edge_bound {k : ℕ} (f : (Fin (k+1)→Bool)→ℝ)
    (z : Fin k→Bool) (i : Fin k) :
    pinnedLeftEdge (fun z=>f (Fin.cons true z)) i z≤flatEdge f i.succ (Fin.cons true z) := by
  unfold pinnedLeftEdge
  split
  · rename_i h
    rw [flatEdge,if_pos (consTrue_gate z i h)]
    simp only [consTrue_toggle]
    rfl
  · exact flatEdge_nonneg f _ _

theorem rightmost_slice_energy_bound {k t : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1) (ht : t<k)
    (f : (Fin k→Bool)→ℝ) :
    (∑ i,pinnedEdgeMean q (fun z=>f (rightmostState k t z)) i)≤
      weightedMean (productWeight (spinWeight q) t)
        (fun z=>∑ i,flatEdge f i (rightmostState k t z)) := by
  unfold pinnedEdgeMean weightedMean
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum;intro z _
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (productWeight_nonneg _ (spinWeight_nonneg hq hQ) _ z)
  calc
    _ ≤ ∑ i:Fin t,flatEdge f (Fin.castLE ht.le i) (rightmostState k t z) :=
      Finset.sum_le_sum fun i _=>rightmostState_edge_bound ht f z i
    _ = ∑ i∈Finset.univ.map (Fin.castLEEmb ht.le),flatEdge f i (rightmostState k t z) :=
      (Finset.sum_map Finset.univ (Fin.castLEEmb ht.le) (fun i=>flatEdge f i (rightmostState k t z))).symm
    _ ≤ _ := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>flatEdge_nonneg f i _)

theorem consTrue_slice_energy_bound {k : ℕ} {q : ℝ} (hq : 0≤q) (hQ : q≤1)
    (f : (Fin (k+1)→Bool)→ℝ) :
    (∑ i,pinnedLeftEdgeMean q (fun z=>f (Fin.cons true z)) i)≤
      weightedMean (productWeight (spinWeight q) k)
        (fun z=>∑ i,flatEdge f i (Fin.cons true z)) := by
  unfold pinnedLeftEdgeMean weightedMean
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum;intro z _
  rw [←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (productWeight_nonneg _ (spinWeight_nonneg hq hQ) _ z)
  have K := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>consTrue_edge_bound f z i)
  change _≤∑ i,flatEdge f i (Fin.cons true z)
  rw [Fin.sum_univ_succ]
  exact K.trans (le_add_of_nonneg_left (flatEdge_nonneg f 0 _))

#print axioms rightmost_slice_energy_bound
#print axioms consTrue_slice_energy_bound
end FA1FLine
