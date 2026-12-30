import ASEPGenericBrownianDyadicNodeApproximation
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepDyadicPrefixGeneral (m j:ℕ)(hj:j≤m)(f:ℕ→ℝ):
    (∑i:Fin m,if i.val<j then f (i.val+1)-f i.val else 0)=f j-f 0:=by
  rw [Finset.sum_fin_eq_sum_range]
  have he(i:ℕ)(hi:i∈Finset.range m):(if h:i<m then if (⟨i,h⟩:Fin m).val<j then f ((⟨i,h⟩:Fin m).val+1)-f (⟨i,h⟩:Fin m).val else 0 else 0)=if i<j then f (i+1)-f i else 0:=by simp [Finset.mem_range.mp hi]
  rw [Finset.sum_congr rfl he,←Finset.sum_filter]
  have h:(Finset.range m).filter (fun i=>i<j)=Finset.range j:=by ext i;simp;exact fun hi=>hi.trans_le hj
  rw [h]
  have H:∀N:ℕ,(∑i∈Finset.range N,(f (i+1)-f i))=f N-f 0:=by
    intro N;induction N with
    | zero=>simp
    | succ N ih=>rw [Finset.sum_range_succ,ih];ring
  exact H j
theorem asepBrownianDyadicPrefix (n j:ℕ)(hj:j≤2^n)(x:ASEPBrownianVectorPath)(l:Fin 2):
    (∑i:Fin (2^n),if i.val<j then asepBrownianVectorDyadicIncrement n x (i,l) else 0)=
    asepContinuousVectorEval x l (asepDyadicNode n j hj)-asepContinuousVectorEval x l (asepDyadicNode n 0 (Nat.zero_le _)):=by
  let f:=fun i:ℕ=>asepContinuousVectorEval x l (asepDyadicNode n (min i (2^n)) (min_le_right _ _))
  have H:=asepDyadicPrefixGeneral (2^n) j hj f
  have he(i:Fin (2^n)):asepBrownianVectorDyadicIncrement n x (i,l)=f (i.val+1)-f i.val:=by
    unfold f asepBrownianVectorDyadicIncrement asepContinuousVectorEval
    simp only [min_eq_left (Nat.succ_le_of_lt i.isLt),min_eq_left i.isLt.le]
    split <;> simp_all
  simp_rw [he]
  simpa [f,min_eq_left hj] using H
theorem asepBrownianDyadicInterval (n a b:ℕ)(ha:a≤b)(hb:b≤2^n)(x:ASEPBrownianVectorPath)(l:Fin 2):
    (∑i:Fin (2^n),if a ≤ i.val ∧ i.val < b then asepBrownianVectorDyadicIncrement n x (i,l) else 0)=
    asepContinuousVectorEval x l (asepDyadicNode n b hb)-asepContinuousVectorEval x l (asepDyadicNode n a (ha.trans hb)):=by
  have he(i:Fin (2^n)):(if a ≤ i.val ∧ i.val < b then asepBrownianVectorDyadicIncrement n x (i,l) else 0)=
    (if i.val<b then asepBrownianVectorDyadicIncrement n x (i,l) else 0)-(if i.val<a then asepBrownianVectorDyadicIncrement n x (i,l) else 0):=by
      by_cases h:i.val<a
      · simp [h,not_le.mpr h,h.trans_le ha]
      · by_cases hb':i.val<b <;> simp [h,le_of_not_gt h,hb']
  simp_rw [he]
  rw [Finset.sum_sub_distrib,asepBrownianDyadicPrefix n b hb,asepBrownianDyadicPrefix n a (ha.trans hb)]
  ring
#print axioms asepDyadicPrefixGeneral
#print axioms asepBrownianDyadicPrefix
#print axioms asepBrownianDyadicInterval
end
end ASEPTwoPin
