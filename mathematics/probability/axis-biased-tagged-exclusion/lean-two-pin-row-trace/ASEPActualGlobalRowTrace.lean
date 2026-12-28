import ASEPActualRowTraceFinite
import ASEPActualGlobalTwoPinCapacity
open Finset BigOperators ENNReal
namespace ASEPTwoPin
noncomputable section

def rowBoundarySites (z:Site) (d:ℤ) (T:Finset ℤ) (N:ℕ) : Finset Site :=
  (rowEdges T N).biUnion (fun e=>{(rowPos z d e.1 e.2.2.1).1,(rowPos z d e.1 e.2.2.1).2,
    (rowPos z d e.1 (ASEPTwoPin3.inc e.2.2.1 e.2.2.2)).1,(rowPos z d e.1 (ASEPTwoPin3.inc e.2.2.1 e.2.2.2)).2})

theorem rowBoundary_cover (z:Site) (d:ℤ) (T:Finset ℤ) (N:ℕ) (e:RowEdge) (he:e∈rowEdges T N) :
    (rowPos z d e.1 e.2.2.1).1∈rowBoundarySites z d T N ∧ (rowPos z d e.1 e.2.2.1).2∈rowBoundarySites z d T N ∧
    (rowPos z d e.1 (ASEPTwoPin3.inc e.2.2.1 e.2.2.2)).1∈rowBoundarySites z d T N ∧
    (rowPos z d e.1 (ASEPTwoPin3.inc e.2.2.1 e.2.2.2)).2∈rowBoundarySites z d T N := by
  unfold rowBoundarySites
  exact ⟨Finset.mem_biUnion.mpr ⟨e,he,by simp⟩,Finset.mem_biUnion.mpr ⟨e,he,by simp⟩,
    Finset.mem_biUnion.mpr ⟨e,he,by simp⟩,Finset.mem_biUnion.mpr ⟨e,he,by simp⟩⟩

theorem actualGlobalFiniteRowTrace (n:ℕ) (h:Finset Site→ℝ) (S:Finset (Finset Site))
    (hcard:∀ B∈S,B.card=n) (hsupp:∀ B∉S,h B=0) (z:Site) (d:ℤ) (T:Finset ℤ) (hT:∀ t∈T,z≠(t,d)) :
    ENNReal.ofReal (∑ t∈T,∑ B∈S,if z∈B ∧ (t,d)∈B then h B^2 else 0)≤
      4*((n-1:ℕ):ℝ≥0∞)*globalExchangeEnergy n h := by
  classical
  let W:=S.biUnion id
  let Fmap:=fun p:ℤ×ASEPTwoPin3.X3=>rowPos z d p.1 p.2
  have hf : (Fmap ⁻¹' (↑(W.product W):Set PairSite)).Finite := Set.Finite.preimage (rowPos_inj z d).injOn (W.product W).finite_toSet
  let F:=hf.toFinset
  let N:=F.sup (fun p=>ASEPTwoPin3.lev p.2)+1
  let V:=W∪rowBoundarySites z d T N
  have hW : ∀ B∈S,B⊆V := by
    intro B hB x hx
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨B,hB,hx⟩))
  have hz : ∀ t∈T,∀ v∈ASEPTwoPin3.shell N,marginal V n h (rowPos z d t v)=0 := by
    intro t ht v hv
    unfold marginal
    have he : ∑ B∈V.powersetCard n,(coeffVector h (rowPos z d t v).1 (rowPos z d t v).2 B)^2=0 := by
      apply Finset.sum_eq_zero;intro B hB
      unfold coeffVector
      split_ifs with hp
      · by_cases hS:B∈S
        · have hxW:(rowPos z d t v).1∈W:=Finset.mem_biUnion.mpr ⟨B,hS,hp.1⟩
          have hyW:(rowPos z d t v).2∈W:=Finset.mem_biUnion.mpr ⟨B,hS,hp.2⟩
          have hF:(t,v)∈F:=hf.mem_toFinset.mpr (Finset.mem_product.mpr ⟨hxW,hyW⟩)
          have hl:ASEPTwoPin3.lev v≤F.sup (fun p=>ASEPTwoPin3.lev p.2):=Finset.le_sup (f:=fun p:ℤ×ASEPTwoPin3.X3=>ASEPTwoPin3.lev p.2) hF
          have hlev:ASEPTwoPin3.lev v=N:=(ASEPTwoPin3.mem_shell v N).mp hv
          exact (by omega : False).elim
        · rw [hsupp B hS];norm_num
      · norm_num
    rw [he,Real.sqrt_zero]
  have hV : ∀ e∈rowEdges T N, let p:=rowPos z d e.1 e.2.2.1; let q:=rowPos z d e.1 (ASEPTwoPin3.inc e.2.2.1 e.2.2.2);
      p.1∈V ∧ p.2∈V ∧ q.1∈V ∧ q.2∈V := by
    intro e he
    have hcov:=rowBoundary_cover z d T N e he
    exact ⟨Finset.mem_union.mpr (Or.inr hcov.1),Finset.mem_union.mpr (Or.inr hcov.2.1),
      Finset.mem_union.mpr (Or.inr hcov.2.2.1),Finset.mem_union.mpr (Or.inr hcov.2.2.2)⟩
  have hc:=actualFiniteRowTrace V n h z d T hT N hz hV
  have hh : ∀ t:ℤ,(∑ B∈S,if z∈B ∧ (t,d)∈B then h B^2 else 0)=∑ B∈V.powersetCard n,if z∈B ∧ (t,d)∈B then h B^2 else 0 := by
    intro t
    apply Finset.sum_subset (fun B hB=>Finset.mem_powersetCard.mpr ⟨hW B hB,hcard B hB⟩)
    intro B hB hBS;rw [hsupp B hBS];split_ifs <;> norm_num
  simp_rw [←hh] at hc
  apply (ENNReal.ofReal_le_ofReal hc).trans
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_natCast]
  norm_num
  exact mul_le_mul_left' (finite_le_global V n h) _

#print axioms actualGlobalFiniteRowTrace
end
end ASEPTwoPin
