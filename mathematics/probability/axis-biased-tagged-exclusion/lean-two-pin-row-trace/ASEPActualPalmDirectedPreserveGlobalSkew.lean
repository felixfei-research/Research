import ASEPActualPalmDirectedPreserveIndexAdjoint
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualDirectedPreserveOffdiagRow (v:Site) (hv:neighbor (0,0) v) (hv0:v≠0) (n:ℕ)
    (f:Finset Site→ℂ) (B:Finset Site) (hB:B.card=n):
    (∑e∈actualReferenceActiveEdges B,actualDirectedPreserveWeight v B e*f (swapSet e.1 e.2 B))=
      (∑a∈actualDirectionalActiveCloud v B,f (swapSet a (a+v) B))-
      (∑a∈actualDirectionalActiveCloud (-v) B,f (swapSet a (a-v) B)):=by
  let S:=actualReferenceActiveEdges B
  have hn:=actualDirectionalNeighborNeg v hv
  have hterm (e:Site×Site):
      actualDirectedPreserveWeight v B e*f (swapSet e.1 e.2 B)=
        (if e.1∈B ∧ e.2=e.1+v then f (swapSet e.1 e.2 B) else 0)-
        (if e.1∈B ∧ e.2=e.1+(-v) then f (swapSet e.1 e.2 B) else 0):=by
    unfold actualDirectedPreserveWeight
    by_cases h:e.1∈B
    · by_cases h1:e.2=e.1+v
      · have h2:e.2≠e.1+(-v):=by
          intro hh;apply hv0
          have hneg:v=-v:=add_left_cancel (h1.symm.trans hh)
          rcases v with ⟨x,y⟩;apply Prod.ext <;> simp at hneg ⊢ <;> omega
        rw [if_pos h,if_pos h1,if_pos ⟨h,h1⟩,if_neg (fun hh=>h2 hh.2),one_mul,sub_zero]
      · simp only [h,h1,if_true,if_false,true_and,←sub_eq_add_neg]
        split_ifs <;> ring
    · simp [h]
  change ∑e∈S,_=_
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib,←Finset.sum_filter,←Finset.sum_filter,
    actualDirectionalEdgeFilter v hv B,actualDirectionalEdgeFilter (-v) hn B]
  rw [Finset.sum_image (fun a _ b _ h=>congrArg Prod.fst h),Finset.sum_image (fun a _ b _ h=>congrArg Prod.fst h)]
  simp only [sub_eq_add_neg]


theorem actualDirectedPreserveInner_eq_edge (v:Site) (hv:neighbor (0,0) v) (hv0:v≠0) (n:ℕ) (f g:GlobalCloudL2):
    actualCylinderCoefficientInner g (actualDirectedPreserveKernel v n f)=∑'a:ActualReferenceIndex n,actualDirectedPreserveOffdiagEdge v n f g a:=by
  let S:Set (Finset Site×(Site×Site)):={a|a.1.card=n∧a.2∈actualReferenceActiveEdges a.1}
  let F:Finset Site×(Site×Site)→ℂ:=fun a=>actualDirectedPreserveWeight v a.1 a.2*star (g a.1)*f (swapSet a.2.1 a.2.2 a.1)
  have hs:Summable fun a:ActualReferenceIndex n=>F a.val:=Summable.of_norm (actualDirectedPreserveOffdiagSummable v n f g)
  have hsum:Summable (S.indicator F):=summable_subtype_iff_indicator.mp hs
  have hsub:(∑'a:ActualReferenceIndex n,actualDirectedPreserveOffdiagEdge v n f g a)=∑'a:Finset Site×(Site×Site),S.indicator F a:=by
    have hsupport:Function.support (S.indicator F)⊆S:=by
      intro a ha;by_contra hn;exact ha (Set.indicator_of_notMem hn _)
    rw [←tsum_subtype_eq_of_support_subset hsupport]
    apply tsum_congr;intro a
    rw [Set.indicator_of_mem (show a.val∈S from a.property)]
    rfl
  rw [hsub,hsum.tsum_prod,actualCylinderCoefficientInner]
  apply tsum_congr;intro B
  by_cases hB:B.card=n
  · rw [actualDirectedPreserveKernelRow v hv hv0 n f B hB,←actualDirectedPreserveOffdiagRow v hv hv0 n f B hB,Finset.mul_sum]
    rw [tsum_eq_sum (s:=actualReferenceActiveEdges B)]
    · apply Finset.sum_congr rfl;intro e he
      rw [Set.indicator_of_mem (show (B,e)∈S from ⟨hB,he⟩)]
      dsimp [F];ring
    · intro e he
      exact Set.indicator_of_notMem (fun h=>he h.2) _
  · rw [actualDirectedPreserveKernelHomogeneous v n f B hB,mul_zero]
    simp [S,hB,Set.indicator_apply]

theorem actualDirectedPreserveInner_skew (v:Site) (hv:neighbor (0,0) v) (hv0:v≠0) (n:ℕ) (f g:GlobalCloudL2):
    actualCylinderCoefficientInner g (actualDirectedPreserveKernel v n f)=
      -star (actualCylinderCoefficientInner f (actualDirectedPreserveKernel v n g)):=by
  rw [actualDirectedPreserveInner_eq_edge v hv hv0 n f g,actualDirectedPreserveInner_eq_edge v hv hv0 n g f]
  exact actualDirectedPreserveOffdiagPairSkew v hv0 n f g

#print axioms actualDirectedPreserveInner_skew
end
end ASEPTwoPin
