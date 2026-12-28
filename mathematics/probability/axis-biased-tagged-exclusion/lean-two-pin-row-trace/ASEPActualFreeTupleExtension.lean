import ASEPActualFreeTupleSymbol
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
abbrev FreeInjectiveTuple (n:ℕ):={x:Fin n→Site//Function.Injective x}
abbrev FreeDegreeCloud (n:ℕ):={B:Finset Site//B.card=n}
def freeTupleOrderEquiv (n:ℕ):FreeInjectiveTuple n≃Σ B:FreeDegreeCloud n,Fin n≃{z:Site//z∈B.val}:=by
  classical
  refine ⟨fun x=>⟨⟨tupleCloud x.val,tupleCloud_card x.val x.property⟩,tupleOrdering x.val x.property⟩,
    fun a=>⟨fun i=>(a.2 i).val,fun i j h=>a.2.injective (Subtype.ext h)⟩,?_,?_⟩
  · intro x;apply Subtype.ext;rfl
  · rintro ⟨B,e⟩
    have h:tupleCloud (fun i=>(e i).val)=B.val:=tupleCloud_ofOrdering _ e
    apply Sigma.ext (Subtype.ext h)
    exact tupleOrdering_heq h _ _ (fun _=>rfl)

def freeTupleIndexEquiv (n:ℕ):(FreeTupleIndex n→ℤ)≃(Fin n→Site):=
  ⟨fun k i=>jointIndexEquiv (fun j=>k (i,j)),
   fun x ij=>(jointIndexEquiv.symm (x ij.1)) ij.2,
   by intro k;funext ij;exact congrFun (jointIndexEquiv.symm_apply_apply _) ij.2,
   by intro x;funext i;exact jointIndexEquiv.apply_symm_apply _⟩

theorem freeTupleExtensionMass (n:ℕ) (g:Finset Site→ℂ):
    (∑' k:FreeTupleIndex n→ℤ,ENNReal.ofReal (‖tupleZeroExtension g (freeTupleIndexEquiv n k)‖^2))=
      homogeneousSqMass n g:=by
  classical
  rw [(freeTupleIndexEquiv n).tsum_eq (fun x:Fin n→Site=>ENNReal.ofReal (‖tupleZeroExtension g x‖^2))]
  let F:=fun x:Fin n→Site=>ENNReal.ofReal (‖tupleZeroExtension g x‖^2)
  have hs:Function.support F⊆{x|Function.Injective x}:=by
    intro x h;by_contra hn
    change ¬Function.Injective x at hn
    exact h (by unfold F tupleZeroExtension;rw [if_neg hn];simp)
  rw [←tsum_subtype_eq_of_support_subset hs]
  change (∑' x:FreeInjectiveTuple n,F x.val)=_
  rw [←(freeTupleOrderEquiv n).symm.tsum_eq (fun x:FreeInjectiveTuple n=>F x.val)]
  change (∑' a:Σ B:FreeDegreeCloud n,Fin n≃{z:Site//z∈B.val},F (fun i=>(a.2 i).val))=_
  rw [ENNReal.tsum_sigma (f:=fun (B:FreeDegreeCloud n) (e:Fin n≃{z:Site//z∈B.val})=>F (fun i=>(e i).val))]
  have ht:∀ B:FreeDegreeCloud n,(∑' e:Fin n≃{z:Site//z∈B.val},F (fun i=>(e i).val))=ENNReal.ofReal (‖g B.val‖^2):=by
    intro B
    rw [tsum_fintype]
    unfold F
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),tupleZeroExtension_orderMass g B.val B.property]
  simp_rw [ht]
  unfold homogeneousSqMass
  let G:=fun B:Finset Site=>if B.card=n then ENNReal.ofReal (‖g B‖^2) else 0
  have hG:Function.support G⊆{B|B.card=n}:=by
    intro B h;by_contra hn
    change B.card≠n at hn
    exact h (by unfold G;rw [if_neg hn])
  change _=∑' B,G B
  rw [←tsum_subtype_eq_of_support_subset hG]
  apply tsum_congr;intro B
  unfold G;rw [if_pos B.property]

theorem freeTupleExtensionSummable (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    Summable fun k:FreeTupleIndex n→ℤ=>‖tupleZeroExtension g (freeTupleIndexEquiv n k)‖^2:=by
  have h:homogeneousSqMass n g≤ENNReal.ofReal (∑' B:Finset Site,‖g B‖^2):=by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hg]
    unfold homogeneousSqMass
    apply ENNReal.tsum_le_tsum
    intro B;split_ifs <;> simp
  rw [←freeTupleExtensionMass n g] at h
  have hfin: (∑' k:FreeTupleIndex n→ℤ,ENNReal.ofReal (‖tupleZeroExtension g (freeTupleIndexEquiv n k)‖^2))≠⊤:=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  let f: (FreeTupleIndex n→ℤ)→NNReal:=fun k=>⟨‖tupleZeroExtension g (freeTupleIndexEquiv n k)‖^2,sq_nonneg _⟩
  have hf:Summable f:=ENNReal.tsum_coe_ne_top_iff_summable.mp (by simp_rw [ENNReal.coe_nnreal_eq];exact hfin)
  exact NNReal.summable_coe.mpr hf

def actualFreeTupleSeq (n:ℕ) (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):FreeTupleSequence n:=
  ⟨fun k=>tupleZeroExtension g (freeTupleIndexEquiv n k),memℓp_gen (by simpa using freeTupleExtensionSummable n g hg)⟩

#print axioms freeTupleOrderEquiv
#print axioms freeTupleExtensionMass
#print axioms actualFreeTupleSeq
end
end ASEPTwoPin
