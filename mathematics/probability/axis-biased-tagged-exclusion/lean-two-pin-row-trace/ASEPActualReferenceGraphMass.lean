import ASEPActualReferenceGraphFinite
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

abbrev ActualReferenceIndex (n:ℕ):={a:Finset Site×(Site×Site)//a.1.card=n∧a.2∈actualReferenceActiveEdges a.1}

def actualReferenceSwapEquiv (n:ℕ):ActualReferenceIndex n≃ActualReferenceIndex n where
  toFun a:=⟨(swapSet a.val.2.1 a.val.2.2 a.val.1,a.val.2),
    (swapSet_card _ _ _).trans a.property.1,(actualReferenceActiveEdges_swap _ _).2 a.property.2⟩
  invFun a:=⟨(swapSet a.val.2.1 a.val.2.2 a.val.1,a.val.2),
    (swapSet_card _ _ _).trans a.property.1,(actualReferenceActiveEdges_swap _ _).2 a.property.2⟩
  left_inv a:=Subtype.ext (Prod.ext (swapSet_inv _ _ _) rfl)
  right_inv a:=Subtype.ext (Prod.ext (swapSet_inv _ _ _) rfl)

theorem actualReferenceIndexTsum (n:ℕ) (F:Finset Site×(Site×Site)→ℝ≥0∞):
    (∑' a:ActualReferenceIndex n,F a.val)=∑' B:Finset Site,if B.card=n then ∑e∈actualReferenceActiveEdges B,F (B,e) else 0:=by
  classical
  let G:Finset Site×(Site×Site)→ℝ≥0∞:=fun a=>if a.1.card=n∧a.2∈actualReferenceActiveEdges a.1 then F a else 0
  have hs:Function.support G⊆{a|a.1.card=n∧a.2∈actualReferenceActiveEdges a.1}:=by
    intro a ha
    by_contra hn
    exact ha (if_neg hn)
  have hsub:(∑' a:ActualReferenceIndex n,F a.val)=∑'a:Finset Site×(Site×Site),G a:=by
    rw [←tsum_subtype_eq_of_support_subset hs]
    apply tsum_congr;intro a;exact (if_pos a.property).symm
  rw [hsub,ENNReal.tsum_prod (f:=fun (B:Finset Site) (e:Site×Site)=>G (B,e))]
  apply tsum_congr;intro B
  by_cases h:B.card=n
  · simp only [G,h,true_and,if_true]
    rw [tsum_eq_sum (s:=actualReferenceActiveEdges B) (fun e he=>if_neg he)]
    apply Finset.sum_congr rfl
    intro e he;exact if_pos he
  · simp [G,h]

theorem actualReferenceIndexMass (n:ℕ) (f:Finset Site→ℂ):
    (∑' a:ActualReferenceIndex n,ENNReal.ofReal (‖f a.val.1‖^2))≤(8*n:ℕ)*homogeneousSqMass n f:=by
  rw [actualReferenceIndexTsum (n:=n) (F:=fun a=>ENNReal.ofReal (‖f a.1‖^2))]
  unfold homogeneousSqMass
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum;intro B
  by_cases h:B.card=n
  · simp only [h,if_true,Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_right'
    exact_mod_cast (actualReferenceActiveEdges_card B).trans_eq (by rw [h])
  · simp [h]

theorem actualReferenceIndexEnergy (n:ℕ) (f:Finset Site→ℂ):
    complexExchangeEnergy n f=∑'a:ActualReferenceIndex n,ENNReal.ofReal (‖f a.val.1-f (swapSet a.val.2.1 a.val.2.2 a.val.1)‖^2):=by
  rw [actualReferenceIndexTsum (n:=n) (F:=fun a=>ENNReal.ofReal (‖f a.1-f (swapSet a.2.1 a.2.2 a.1)‖^2))]
  exact actualReferenceFiniteEnergy n f

#print axioms actualReferenceIndexMass
#print axioms actualReferenceIndexEnergy
end
end ASEPTwoPin
