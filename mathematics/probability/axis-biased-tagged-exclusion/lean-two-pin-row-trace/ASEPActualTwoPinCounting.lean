import ASEPActualExchangeMarginal
open Finset BigOperators
namespace ASEPTwoPin
noncomputable section

def adjPairs (V:Finset Site) : Finset (Site×Site) := by
  classical
  exact (V.product V).filter (fun a=>neighbor a.1 a.2)

def exchangeEnergy (V:Finset Site) (n:ℕ) (h:Finset Site→ℝ) : ℝ :=
  ∑ a∈adjPairs V, ∑ B∈V.powersetCard n, (h B-h (swapSet a.1 a.2 B))^2

theorem triple_decompose (V:Finset Site) : triples V=((adjPairs V).product V).filter (fun t=>t.1.1≠t.2 ∧ t.1.2≠t.2) := by
  classical
  ext t
  rw [triples,Finset.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨ht,hn,hx,hy⟩
    obtain ⟨hab,hc⟩:=Finset.mem_product.mp ht
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hab,hn⟩,hc⟩,hx,hy⟩
  · rintro ⟨ht,hx,hy⟩
    obtain ⟨hab,hc⟩:=Finset.mem_product.mp ht
    obtain ⟨hab',hn⟩:=Finset.mem_filter.mp hab
    exact ⟨Finset.mem_product.mpr ⟨hab',hc⟩,hn,hx,hy⟩

theorem spectator_count (V B:Finset Site) (n:ℕ) (x:Site) (hB:B∈V.powersetCard n) (g:ℝ) (hg:0≤g) :
    ∑ y∈V, (if x≠y ∧ x∈B ∧ y∈B then g else 0) ≤ ((n-1:ℕ):ℝ)*g := by
  classical
  obtain ⟨hsub,hcard⟩:=Finset.mem_powersetCard.mp hB
  by_cases hx:x∈B
  · have hh : V.filter (fun y=>x≠y ∧ x∈B ∧ y∈B)=B.erase x:=by
      ext y
      simp only [Finset.mem_filter,Finset.mem_erase,hx,true_and]
      constructor
      · intro h; exact ⟨h.2.1.symm,h.2.2⟩
      · intro h; exact ⟨hsub h.2,h.1.symm,h.2⟩
    rw [←Finset.sum_filter,hh,Finset.sum_const,Finset.card_erase_of_mem hx,hcard,nsmul_eq_mul]
  · simp [hx,mul_nonneg (show 0≤((n-1:ℕ):ℝ) by positivity) hg]

theorem pairEnergy_count (V:Finset Site) (n:ℕ) (h:Finset Site→ℝ) :
    (∑ t∈triples V, (marginal V n h (t.1.1,t.2)-marginal V n h (t.1.2,t.2))^2) ≤
      ((n-1:ℕ):ℝ)*exchangeEnergy V n h := by
  classical
  rw [triple_decompose,Finset.sum_filter]
  change (∑ t∈(adjPairs V) ×ˢ V, if t.1.1≠t.2 ∧ t.1.2≠t.2 then (marginal V n h (t.1.1,t.2)-marginal V n h (t.1.2,t.2))^2 else 0)≤_
  rw [Finset.sum_product,exchangeEnergy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hv:=Finset.mem_product.mp (Finset.mem_filter.mp ha).1
  calc
    _ ≤ ∑ y∈V, ∑ B∈V.powersetCard n, if a.1≠y ∧ a.1∈B ∧ y∈B then (h B-h (swapSet a.1 a.2 B))^2 else 0 := by
      apply Finset.sum_le_sum; intro y hy
      split_ifs with hy'
      · have he:=marginal_exchange V n h a.1 a.2 y hv.1 hv.2 hy'.1.symm hy'.2.symm
        apply he.trans
        apply Finset.sum_le_sum;intro B hB
        simp [hy'.1]
      · exact Finset.sum_nonneg fun B _=>by split_ifs <;> positivity
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_le_sum;intro B hB
      exact spectator_count V B n a.1 hB _ (sq_nonneg _)

theorem actualTwoPinFinite (V:Finset Site) (n:ℕ) (h:Finset Site→ℝ)
    (a b:Site) (hab:a≠b) (N:ℕ)
    (hz:∀ z∈shell N,marginal V n h (pos a b z)=0)
    (hV:∀ e∈edges N, let p:=pos a b e.2.1; let q:=pos a b (inc e.2.1 e.2.2);
      p.1∈V ∧ p.2∈V ∧ q.1∈V ∧ q.2∈V) :
    (∑ B∈V.powersetCard n, if a∈B ∧ b∈B then (h B)^2 else 0)≤
      12*((n-1:ℕ):ℝ)*exchangeEnergy V n h := by
  have hc:=pairCapacity V a b hab N (marginal V n h) (marginal_symm V n h) hz hV
  unfold marginal at hc
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)] at hc
  have he:=pairEnergy_count V n h
  have hh: ∑ B∈V.powersetCard n,(coeffVector h a b B)^2 = ∑ B∈V.powersetCard n, if a∈B ∧ b∈B then (h B)^2 else 0 := by
    apply Finset.sum_congr rfl;intro B hB; unfold coeffVector; split_ifs <;> simp
  rw [hh] at hc
  apply hc.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

#print axioms spectator_count
#print axioms pairEnergy_count
#print axioms actualTwoPinFinite
end
end ASEPTwoPin
