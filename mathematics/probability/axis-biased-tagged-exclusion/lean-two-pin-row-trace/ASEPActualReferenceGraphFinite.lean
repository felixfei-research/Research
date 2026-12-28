import ASEPActualBulkWeightedCutoff
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualReferenceActiveEdges (B:Finset Site):Finset (Site×Site):=by
  classical exact (B.biUnion incidentEdges).filter (fun e=>neighbor e.1 e.2 ∧ ¬(e.1∈B ↔ e.2∈B))

theorem actualReferenceActiveEdges_mem (B:Finset Site) (e:Site×Site):
    e∈actualReferenceActiveEdges B ↔ neighbor e.1 e.2 ∧ ¬(e.1∈B ↔ e.2∈B):=by
  classical
  unfold actualReferenceActiveEdges
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨Finset.mem_biUnion.mpr ?_,h⟩
    by_cases hx:e.1∈B
    · exact ⟨e.1,hx,incidentEdges_mem _ e h.1 (Or.inl rfl)⟩
    · have hy:e.2∈B:=by by_contra hn;exact h.2 (by tauto)
      exact ⟨e.2,hy,incidentEdges_mem _ e h.1 (Or.inr rfl)⟩

theorem actualReferenceActiveEdges_card (B:Finset Site):(actualReferenceActiveEdges B).card≤8*B.card:=by
  classical
  unfold actualReferenceActiveEdges
  apply (Finset.card_filter_le _ _).trans
  apply Finset.card_biUnion_le.trans
  calc
    ∑ x∈B,(incidentEdges x).card≤∑ x∈B,8:=Finset.sum_le_sum (fun x hx=>incidentEdges_card x)
    _=8*B.card:=by simp [Nat.mul_comm]

theorem actualReferenceActiveEdges_swap (B:Finset Site) (e:Site×Site):
    e∈actualReferenceActiveEdges (swapSet e.1 e.2 B)↔e∈actualReferenceActiveEdges B:=by
  rw [actualReferenceActiveEdges_mem,actualReferenceActiveEdges_mem,swapSet_mem,swapSet_mem]
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right]
  tauto

theorem actualReferenceFiniteEnergy (n:ℕ) (f:Finset Site→ℂ):
    complexExchangeEnergy n f=∑' B:Finset Site,if B.card=n then
      ∑e∈actualReferenceActiveEdges B,ENNReal.ofReal (‖f B-f (swapSet e.1 e.2 B)‖^2) else 0:=by
  classical
  unfold complexExchangeEnergy
  rw [←(Equiv.prodComm (Finset Site) (Site×Site)).tsum_eq]
  change (∑' a:Finset Site×(Site×Site), if neighbor a.2.1 a.2.2 ∧ a.1.card=n then ENNReal.ofReal (‖f a.1-f (swapSet a.2.1 a.2.2 a.1)‖^2) else 0)=_
  rw [ENNReal.tsum_prod (f:=fun (B:Finset Site) (e:Site×Site)=>if neighbor e.1 e.2 ∧ B.card=n then ENNReal.ofReal (‖f B-f (swapSet e.1 e.2 B)‖^2) else 0)]
  apply tsum_congr;intro B
  by_cases hc:B.card=n
  · simp only [hc,and_true,if_true]
    rw [tsum_eq_sum (s:=actualReferenceActiveEdges B)]
    · apply Finset.sum_congr rfl;intro e he
      rw [if_pos ((actualReferenceActiveEdges_mem B e).mp he).1]
    · intro e he
      by_cases hn:neighbor e.1 e.2
      · have hsame:e.1∈B↔e.2∈B:=by
          by_contra hn'; exact he ((actualReferenceActiveEdges_mem B e).mpr ⟨hn,hn'⟩)
        rw [if_pos hn,swapSet_fixed_of_both _ _ _ hsame];simp
      · simp [hn]
  · simp [hc]

#print axioms actualReferenceActiveEdges_card
#print axioms actualReferenceFiniteEnergy
end
end ASEPTwoPin
