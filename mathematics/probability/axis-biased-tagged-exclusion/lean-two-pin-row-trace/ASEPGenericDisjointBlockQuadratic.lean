import ASEPGenericBrownianDyadicPrefix
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFinIntervalConstantSum (N a b:ℕ)(ha:a≤b)(hb:b≤N)(c:ℝ):
    (∑j:Fin N,if a ≤ j.val ∧ j.val < b then c else 0)=((b:ℝ)-a)*c:=by
  have hp(j:ℕ)(hj:j≤N):(∑i:Fin N,if i.val<j then c else 0)=(j:ℝ)*c:=by
    have H:=asepDyadicPrefixGeneral N j hj (fun i=>(i:ℝ)*c)
    have he(i:Fin N):((i.val+1:ℕ):ℝ)*c-(i.val:ℝ)*c=c:=by push_cast;ring
    simpa only [he,Nat.cast_zero,zero_mul,sub_zero] using H
  have he(j:Fin N):(if a ≤ j.val ∧ j.val < b then c else 0)=(if j.val<b then c else 0)-(if j.val<a then c else 0):=by
    by_cases h:j.val<a
    · simp [h,not_le.mpr h,h.trans_le ha]
    · by_cases h':j.val<b <;> simp [h,le_of_not_gt h,h']
  simp_rw [he]
  rw [Finset.sum_sub_distrib,hp b hb,hp a (ha.trans hb)]
  ring
theorem asepFiniteDisjointSquare {I:Type*}[Fintype I](s:I→Prop)[∀i,Decidable (s i)](h:∀i j,s i→s j→i=j)(c:I→ℝ):
    (∑i:I,if s i then c i else 0)^2=∑i:I,if s i then (c i)^2 else 0:=by
  by_cases he:∃i,s i
  · obtain ⟨i,hi⟩:=he
    rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj;exact if_neg (fun hs=>hj (h j i hs hi))
    · simp
    · intro j _ hj;exact if_neg (fun hs=>hj (h j i hs hi))
    · simp
  · have hn(i:I):¬s i:=fun hs=>he ⟨i,hs⟩
    simp [hn]
theorem asepDisjointBlockQuadratic {I:Type*}[Fintype I](N:ℕ)(a b:I→ℕ)(ha:∀i,a i≤b i)(hb:∀i,b i≤N)
    (hdisj:∀i j q,a i≤q→q<b i→a j≤q→q<b j→i=j)(c:I→ℝ):
    (∑q:Fin N,(∑i:I,if a i ≤ q.val ∧ q.val < b i then c i else 0)^2)=∑i:I,((b i:ℝ)-a i)*(c i)^2:=by
  have H(q:Fin N): (∑i:I,if a i ≤ q.val ∧ q.val < b i then c i else 0)^2=
    ∑i:I,if a i ≤ q.val ∧ q.val < b i then (c i)^2 else 0:=
      asepFiniteDisjointSquare _ (fun i j hi hj=>hdisj i j q.val hi.1 hi.2 hj.1 hj.2) c
  simp_rw [H]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _=>asepFinIntervalConstantSum N (a i) (b i) (ha i) (hb i) ((c i)^2))
#print axioms asepFinIntervalConstantSum
#print axioms asepFiniteDisjointSquare
#print axioms asepDisjointBlockQuadratic
end
end ASEPTwoPin
