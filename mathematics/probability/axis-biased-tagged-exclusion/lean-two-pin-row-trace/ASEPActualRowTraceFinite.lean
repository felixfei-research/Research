import ASEPActualRowOrthantGeometry
import ASEPActualTwoPinCounting
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section

theorem rowPairCapacity (V:Finset Site) (z:Site) (d:ℤ) (T:Finset ℤ) (hT:∀ t∈T,z≠(t,d)) (N:ℕ)
    (r:PairSite→ℝ) (hs:∀ x y,r (x,y)=r (y,x))
    (hz:∀ t∈T,∀ v∈ASEPTwoPin3.shell N,r (rowPos z d t v)=0)
    (hV:∀ e∈rowEdges T N, let p:=rowPos z d e.1 e.2.2.1; let q:=rowPos z d e.1 (ASEPTwoPin3.inc e.2.2.1 e.2.2.2);
      p.1∈V ∧ p.2∈V ∧ q.1∈V ∧ q.2∈V) :
    (∑ t∈T,r (z,(t,d))^2)≤4*(∑ t∈triples V,(r (t.1.1,t.2)-r (t.1.2,t.2))^2) := by
  have hp : (∑ t∈T,r (z,(t,d))^2)≤2*(∑ t∈T,∑ k∈Finset.range N,∑ v∈ASEPTwoPin3.shell k,∑ i,(r (rowPos z d t v)-r (rowPos z d t (ASEPTwoPin3.inc v i)))^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro t ht
    have hh:=ASEPTwoPin3.pointCapacity3 (fun v=>r (rowPos z d t v)) N (hz t ht)
    change r (rowPos z d t 0)^2≤_ at hh
    rwa [rowPos0] at hh
  have hsum : (∑ t∈T,∑ k∈Finset.range N,∑ v∈ASEPTwoPin3.shell k,∑ i,(r (rowPos z d t v)-r (rowPos z d t (ASEPTwoPin3.inc v i)))^2)=
      ∑ e∈(rowEdges T N).image (rowEdgeData z d),diffEnergy r e := by
    rw [Finset.sum_image (rowEdgeData_inj z d T hT N)]
    change _=∑ e∈T ×ˢ (ASEPTwoPin3.edges N),diffEnergy r (rowEdgeData z d e)
    rw [Finset.sum_product]
    simp only [ASEPTwoPin3.edges,Finset.sum_sigma]
    apply Finset.sum_congr rfl;intro t ht
    simp only [rowEdgeData,diffEnergy,movingData_src,movingData_dst _ _ (rowPos_edge z d t (hT t ht) _ _)]
  rw [hsum] at hp
  have hsub : (rowEdges T N).image (rowEdgeData z d) ⊆ (triples V).product (Finset.univ:Finset Bool) := by
    intro g hg
    obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hg
    exact Finset.mem_product.mpr ⟨movingData_mem _ _ _ (rowPos_edge z d e.1 (hT e.1 (Finset.mem_product.mp he).1) _ _) (hV e he),Finset.mem_univ _⟩
  have hb:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _=>sq_nonneg (r (srcNode e)-r (dstNode e)))
  apply hp.trans
  calc
    _ ≤ 2*(∑ e∈(triples V).product (Finset.univ:Finset Bool),diffEnergy r e) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by
      change 2*(∑ e∈(triples V) ×ˢ (Finset.univ:Finset Bool),diffEnergy r e)=_
      rw [Finset.sum_product]
      have he : ∀ t:Triple, ∀ flag:Bool, diffEnergy r (t,flag)=(r (t.1.1,t.2)-r (t.1.2,t.2))^2 := by
        intro t flag; cases flag
        · simp [diffEnergy,srcNode,dstNode]
        · simp [diffEnergy,srcNode,dstNode];rw [hs t.2 t.1.1,hs t.2 t.1.2]
      simp_rw [he]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
      rw [←Finset.mul_sum]; ring

theorem actualFiniteRowTrace (V:Finset Site) (n:ℕ) (h:Finset Site→ℝ) (z:Site) (d:ℤ)
    (T:Finset ℤ) (hT:∀ t∈T,z≠(t,d)) (N:ℕ)
    (hz:∀ t∈T,∀ v∈ASEPTwoPin3.shell N,marginal V n h (rowPos z d t v)=0)
    (hV:∀ e∈rowEdges T N, let p:=rowPos z d e.1 e.2.2.1; let q:=rowPos z d e.1 (ASEPTwoPin3.inc e.2.2.1 e.2.2.2);
      p.1∈V ∧ p.2∈V ∧ q.1∈V ∧ q.2∈V) :
    (∑ t∈T,∑ B∈V.powersetCard n, if z∈B ∧ (t,d)∈B then (h B)^2 else 0)≤
      4*((n-1:ℕ):ℝ)*exchangeEnergy V n h := by
  have hc:=rowPairCapacity V z d T hT N (marginal V n h) (marginal_symm V n h) hz hV
  have hsum : ∀ t:ℤ, marginal V n h (z,(t,d))^2=∑ B∈V.powersetCard n,if z∈B ∧ (t,d)∈B then h B^2 else 0 := by
    intro t
    unfold marginal
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
    apply Finset.sum_congr rfl;intro B hB; unfold coeffVector;split_ifs <;> simp
  simp_rw [hsum] at hc
  apply hc.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (pairEnergy_count V n h) (by norm_num)

#print axioms rowPairCapacity
#print axioms actualFiniteRowTrace
end
end ASEPTwoPin
