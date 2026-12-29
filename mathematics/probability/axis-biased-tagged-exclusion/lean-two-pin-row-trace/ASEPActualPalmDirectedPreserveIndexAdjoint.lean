import ASEPActualPalmFlatBulkPreservingKernelExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualReferenceActiveEdges_reverse (B:Finset Site) (e:Site×Site):
    e.swap∈actualReferenceActiveEdges B↔e∈actualReferenceActiveEdges B:=by
  rw [actualReferenceActiveEdges_mem,actualReferenceActiveEdges_mem]
  change (neighbor e.2 e.1 ∧ ¬(e.2∈B↔e.1∈B))↔_
  rw [neighbor_symm e.2 e.1]
  tauto

def actualReferenceIndexReverse (n:ℕ):ActualReferenceIndex n≃ActualReferenceIndex n where
  toFun a:=⟨(a.val.1,a.val.2.swap),a.property.1,(actualReferenceActiveEdges_reverse _ _).2 a.property.2⟩
  invFun a:=⟨(a.val.1,a.val.2.swap),a.property.1,(actualReferenceActiveEdges_reverse _ _).2 a.property.2⟩
  left_inv _:=Subtype.ext rfl
  right_inv _:=Subtype.ext rfl

def actualReferenceIndexSwapReverse (n:ℕ):ActualReferenceIndex n≃ActualReferenceIndex n:=
  (actualReferenceSwapEquiv n).trans (actualReferenceIndexReverse n)

theorem actualDirectedPreserveWeightSwapReverse (v:Site) (hv:v≠0) (B:Finset Site) (e:Site×Site) (he:e∈actualReferenceActiveEdges B):
    actualDirectedPreserveWeight v (swapSet e.1 e.2 B) e.swap = -actualDirectedPreserveWeight v B e:=by
  have hneq:¬(e.1∈B↔e.2∈B):=(actualReferenceActiveEdges_mem B e).1 he |>.2
  unfold actualDirectedPreserveWeight
  change (if e.2∈swapSet e.1 e.2 B then _ else 0) = -_
  have hm:e.2∈swapSet e.1 e.2 B↔e.1∈B:=by rw [swapSet_mem,Equiv.swap_apply_right]
  simp only [hm]
  by_cases h:e.1∈B
  · rw [if_pos h,if_pos h]
    have he1:(e.1=e.2+v)↔e.2=e.1-v:=by constructor <;> intro h <;> rw [h] <;> simp
    have he2:(e.1=e.2-v)↔e.2=e.1+v:=by constructor <;> intro h <;> rw [h] <;> simp
    change (if e.1=e.2+v then (1:ℂ) else if e.1=e.2-v then -1 else 0)=
      -(if e.2=e.1+v then 1 else if e.2=e.1-v then -1 else 0)
    simp only [he1,he2]
    by_cases hf:e.2=e.1+v
    · have hn:e.2≠e.1-v:=by
        intro hh
        have hneg:v=-v:=add_left_cancel (hf.symm.trans (by simpa [sub_eq_add_neg] using hh))
        apply hv
        rcases v with ⟨x,y⟩;apply Prod.ext <;> simp at hneg ⊢ <;> omega
      rw [if_neg hn,if_pos hf,if_pos hf]
    · by_cases hb:e.2=e.1-v
      · rw [if_pos hb,if_neg hf,if_pos hb]
        norm_num
      · rw [if_neg hb,if_neg hf,if_neg hf,if_neg hb,neg_zero]
  · rw [if_neg h,if_neg h,neg_zero]

def actualDirectedPreserveOffdiagEdge (v:Site) (n:ℕ) (f g:GlobalCloudL2) (a:ActualReferenceIndex n):ℂ:=
  actualDirectedPreserveWeight v a.val.1 a.val.2*star (g a.val.1)*f (swapSet a.val.2.1 a.val.2.2 a.val.1)

theorem actualDirectedPreserveOffdiagSummable (v:Site) (n:ℕ) (f g:GlobalCloudL2):
    Summable fun a=>‖actualDirectedPreserveOffdiagEdge v n f g a‖:=by
  have hf:Summable fun B:Finset Site=>‖f B‖^2:=by simpa using (lp.memℓp f).summable (by norm_num)
  have hg:Summable fun B:Finset Site=>‖g B‖^2:=by simpa using (lp.memℓp g).summable (by norm_num)
  have hmass (u:GlobalCloudL2) (hu:Summable fun B:Finset Site=>‖u B‖^2):
      (∑'a:ActualReferenceIndex n,ENNReal.ofReal (‖u a.val.1‖^2))≠⊤:=by
    have hm:homogeneousSqMass n u≠⊤:=by
      apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hu]
      unfold homogeneousSqMass;apply ENNReal.tsum_le_tsum;intro B;split_ifs <;> simp
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) hm) (actualReferenceIndexMass n u)
  have hterm (a:ActualReferenceIndex n):ENNReal.ofReal ‖actualDirectedPreserveOffdiagEdge v n f g a‖≤
    ENNReal.ofReal (‖g a.val.1‖^2)+ENNReal.ofReal (‖f (swapSet a.val.2.1 a.val.2.2 a.val.1)‖^2):=by
    unfold actualDirectedPreserveOffdiagEdge
    rw [norm_mul,norm_mul,norm_star,←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hw:=actualDirectedPreserveWeightBound v a.val.1 a.val.2
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (norm_nonneg (g a.val.1))) (norm_nonneg (f (swapSet a.val.2.1 a.val.2.2 a.val.1)))
    nlinarith [sq_nonneg (‖g a.val.1‖-‖f (swapSet a.val.2.1 a.val.2.2 a.val.1)‖)]
  have hfin:(∑'a:ActualReferenceIndex n,ENNReal.ofReal ‖actualDirectedPreserveOffdiagEdge v n f g a‖)≠⊤:=by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hterm)
    rw [ENNReal.tsum_add]
    have he:(∑'a:ActualReferenceIndex n,ENNReal.ofReal (‖f (swapSet a.val.2.1 a.val.2.2 a.val.1)‖^2))=
      ∑'a:ActualReferenceIndex n,ENNReal.ofReal (‖f a.val.1‖^2):=
        (actualReferenceSwapEquiv n).tsum_eq (fun a:ActualReferenceIndex n=>ENNReal.ofReal (‖f a.val.1‖^2))
    rw [he]
    exact ENNReal.add_ne_top.mpr ⟨hmass g hg,hmass f hf⟩
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hfin

theorem actualDirectedPreserveOffdiagPairSkew (v:Site) (hv:v≠0) (n:ℕ) (f g:GlobalCloudL2):
    (∑'a:ActualReferenceIndex n,actualDirectedPreserveOffdiagEdge v n f g a)=
      -star (∑'a:ActualReferenceIndex n,actualDirectedPreserveOffdiagEdge v n g f a):=by
  rw [←(actualReferenceIndexSwapReverse n).tsum_eq (actualDirectedPreserveOffdiagEdge v n f g),tsum_star,←tsum_neg]
  apply tsum_congr;intro a
  let B:=a.val.1
  let e:=a.val.2
  change actualDirectedPreserveWeight v (swapSet e.1 e.2 B) e.swap*star (g (swapSet e.1 e.2 B))*
    f (swapSet e.2 e.1 (swapSet e.1 e.2 B))=
    -star (actualDirectedPreserveWeight v B e*star (f B)*g (swapSet e.1 e.2 B))
  rw [actualDirectedPreserveWeightSwapReverse v hv B e a.property.2,swapSet_symm e.2 e.1,swapSet_inv,star_mul,star_mul,star_star]
  have hr:star (actualDirectedPreserveWeight v B e)=actualDirectedPreserveWeight v B e:=by unfold actualDirectedPreserveWeight;split_ifs <;> simp
  rw [hr]
  ring

#print axioms actualDirectedPreserveOffdiagSummable
#print axioms actualDirectedPreserveOffdiagPairSkew
end
end ASEPTwoPin
