import ASEPActualBondSwapTriangle
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical

def actualRelationEnergy (R:Site→Site→Prop) (n:ℕ) (f:Finset Site→ℂ):ℝ≥0∞:=
  ∑' p:Site×Site,if R p.1 p.2 then actualBondEnergy n f p.1 p.2 else 0

theorem actualReferenceRelationEnergy (n:ℕ) (f:Finset Site→ℂ):
    actualRelationEnergy neighbor n f=complexExchangeEnergy n f:=by
  unfold actualRelationEnergy complexExchangeEnergy
  rw [ENNReal.tsum_prod (f:=fun p:Site×Site=>fun B:Finset Site=>if neighbor p.1 p.2 ∧ B.card=n then ENNReal.ofReal (‖f B-f (swapSet p.1 p.2 B)‖^2) else 0)]
  apply tsum_congr
  intro p
  unfold actualBondEnergy
  split_ifs with h
  · simp [h]
  · simp [h]

theorem actualRelationEnergy_mono (R S:Site→Site→Prop) (n:ℕ) (f:Finset Site→ℂ)
    (h:∀a b,R a b→S a b):
    actualRelationEnergy R n f≤actualRelationEnergy S n f:=by
  apply ENNReal.tsum_le_tsum
  intro p
  by_cases hp:R p.1 p.2
  · simp [hp,h _ _ hp]
  · simp [hp]

theorem actualRelationEnergy_union (R S:Site→Site→Prop) (n:ℕ) (f:Finset Site→ℂ):
    actualRelationEnergy (fun a b=>R a b∨S a b) n f≤actualRelationEnergy R n f+actualRelationEnergy S n f:=by
  unfold actualRelationEnergy
  rw [←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro p
  by_cases hR:R p.1 p.2 <;> by_cases hS:S p.1 p.2 <;> simp [hR,hS]

theorem actualRelationEnergy_reverse (R:Site→Site→Prop) (n:ℕ) (f:Finset Site→ℂ):
    actualRelationEnergy (fun a b=>R b a) n f=actualRelationEnergy R n f:=by
  unfold actualRelationEnergy
  calc
    _=(∑'p:Site×Site,if R p.1 p.2 then actualBondEnergy n f p.2 p.1 else 0):=by
      exact (Equiv.prodComm Site Site).tsum_eq (fun p:Site×Site=>if R p.1 p.2 then actualBondEnergy n f p.2 p.1 else 0)
    _=_:=by apply tsum_congr;intro p;rw [actualBondEnergy_symm n f p.2 p.1]

theorem actualRelationEnergy_forward (R F:Site→Site→Prop) (n:ℕ) (f:Finset Site→ℂ)
    (h:∀a b,R a b→F a b∨F b a):
    actualRelationEnergy R n f≤2*actualRelationEnergy F n f:=by
  apply (actualRelationEnergy_mono R (fun a b=>F a b∨F b a) n f h).trans
  apply (actualRelationEnergy_union F (fun a b=>F b a) n f).trans
  rw [actualRelationEnergy_reverse,two_mul]

theorem actualRelationEnergy_single (P:Site→Prop) (d:Site→Site) (n:ℕ) (f:Finset Site→ℂ):
    actualRelationEnergy (fun a b=>P a∧b=d a) n f=
      ∑' a:Site,if P a then actualBondEnergy n f a (d a) else 0:=by
  unfold actualRelationEnergy
  dsimp only
  have he:(∑'p:Site×Site,if P p.1 ∧ p.2=d p.1 then actualBondEnergy n f p.1 p.2 else 0)=
      ∑' a:Site,∑' b:Site,if P a ∧ b=d a then actualBondEnergy n f a b else 0:=ENNReal.tsum_prod (f:=fun a b:Site=>if P a ∧ b=d a then actualBondEnergy n f a b else 0)
  convert he.trans _ using 1
  · apply tsum_congr;intro p;split_ifs <;> rfl
  apply tsum_congr
  intro a
  by_cases ha:P a
  · simp only [ha,true_and,if_true]
    calc
      _=(∑' b:Site,if b=d a then actualBondEnergy n f a (d a) else 0):=by
        apply tsum_congr;intro b;split_ifs <;> simp_all
      _=_:=tsum_ite_eq _ _
  · simp [ha]

theorem actualRelationEnergy_selected (R:Site→Site→Prop) (P:Site→Prop) (d:Site→Site)
    (n:ℕ) (f:Finset Site→ℂ) (h:∀a,P a→R a (d a)):
    (∑'a:Site,if P a then actualBondEnergy n f a (d a) else 0)≤actualRelationEnergy R n f:=by
  rw [←actualRelationEnergy_single P d]
  exact actualRelationEnergy_mono _ _ n f (by rintro a b ⟨ha,rfl⟩;exact h a ha)

#print axioms actualReferenceRelationEnergy
#print axioms actualRelationEnergy_forward
#print axioms actualRelationEnergy_single
end
end ASEPTwoPin
