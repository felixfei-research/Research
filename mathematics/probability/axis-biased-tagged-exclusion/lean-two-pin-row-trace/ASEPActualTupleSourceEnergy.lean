import ASEPActualTupleAnchoredReverse
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def tupleInjectiveSourceMass {n:ℕ} (f:Finset Site→ℂ) (m:ActualTupleMove n):ℝ≥0∞:=by
  classical exact if Function.Injective m.val.1 then actualTupleMoveMass f m else 0

theorem actualTupleEnergy_sourceBound (n:ℕ) (χ:(Fin 2→ℤ)→ℂ) (f:Finset Site→ℂ)
    (hf:actualFiberCovariant χ f) (hc:∀ k,‖χ k‖=1):
    (∑' m:ActualTupleMove n,actualTupleMoveMass f m)≤2*(∑' m:ActualTupleMove n,tupleInjectiveSourceMass f m):=by
  classical
  have h:∀ m:ActualTupleMove n,actualTupleMoveMass f m≤
      tupleInjectiveSourceMass f m+tupleInjectiveSourceMass f (actualTupleMoveReverse m):=by
    intro m
    unfold tupleInjectiveSourceMass
    by_cases hx:Function.Injective m.val.1
    · rw [if_pos hx];exact le_add_of_nonneg_right (zero_le _)
    · rw [if_neg hx,zero_add]
      by_cases hy:Function.Injective (tupleMoveAfter m)
      · have hrev:Function.Injective (actualTupleMoveReverse m).val.1:= (tupleJointShift_inj_iff _ _).2 hy
        rw [if_pos hrev,actualTupleMoveMass_reverse χ f hf hc]
      · have h0:actualTupleMoveMass f m=0:=by
          unfold actualTupleMoveMass tupleZeroExtension
          rw [if_neg hx,if_neg hy,sub_zero,norm_zero,zero_pow (by decide:2≠0),ENNReal.ofReal_zero]
        rw [h0];exact zero_le _
  apply (ENNReal.tsum_le_tsum h).trans
  rw [ENNReal.tsum_add]
  have he:= (actualTupleMoveReverseEquiv n).tsum_eq (tupleInjectiveSourceMass f)
  change (∑' m:ActualTupleMove n,tupleInjectiveSourceMass f (actualTupleMoveReverse m))=
    ∑' m:ActualTupleMove n,tupleInjectiveSourceMass f m at he
  rw [he,two_mul]

abbrev ActualTupleInjectiveSource (n:ℕ):={m:ActualTupleMove n//Function.Injective m.val.1}
abbrev ActualTupleMarkedCloud (n:ℕ):={E:JointMarkedBase//neighbor E.val.1.1 E.val.1.2∧E.val.2.card=n∧(0,0)∈E.val.2}

def tupleSourceMarkedCloud (n:ℕ) (m:ActualTupleInjectiveSource n):ActualTupleMarkedCloud n:=
  ⟨⟨(((0,0),m.val.val.2.2),tupleCloud m.val.val.1),rfl⟩,m.val.property.2,tupleCloud_card _ m.property,
    (tupleCloud_mem _ _).2 ⟨m.val.val.2.1,m.val.property.1⟩⟩

def tupleSourceOrder (n:ℕ) (m:ActualTupleInjectiveSource n):
    Fin n≃{z:Site//z∈(tupleSourceMarkedCloud n m).val.val.2}:=
  tupleOrdering m.val.val.1 m.property

def tupleSourceToOrdered (n:ℕ)(m:ActualTupleInjectiveSource n):
    Σ E:ActualTupleMarkedCloud n,Fin n≃{z:Site//z∈E.val.val.2}:=
  ⟨tupleSourceMarkedCloud n m,tupleSourceOrder n m⟩

def orderedToTupleSource (n:ℕ)
    (a:Σ E:ActualTupleMarkedCloud n,Fin n≃{z:Site//z∈E.val.val.2}):ActualTupleInjectiveSource n:=by
  let E:=a.1
  let e:=a.2
  let x:=fun i:Fin n=>(e i).val
  let i:=e.symm ⟨(0,0),E.property.2.2⟩
  refine ⟨⟨(x,i,E.val.val.1.2),?_⟩,?_⟩
  · constructor
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨(0,0),E.property.2.2⟩)
    · have h:=E.property.1;rw [E.val.property] at h;exact h
  · intro a b h;exact e.injective (Subtype.ext h)

theorem tupleSource_left_inv (n:ℕ) (m:ActualTupleInjectiveSource n):
    orderedToTupleSource n (tupleSourceToOrdered n m)=m:=by
  apply Subtype.ext;apply Subtype.ext
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change (tupleSourceOrder n m).symm ⟨(0,0),_⟩=m.val.val.2.1
      apply (tupleSourceOrder n m).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact m.val.property.1.symm
    · rfl

theorem tupleOrdering_heq {n:ℕ} {B C:Finset Site} (h:B=C)
    (e:Fin n≃{z:Site//z∈B}) (g:Fin n≃{z:Site//z∈C})
    (he:∀ i,(e i).val=(g i).val):HEq e g:=by
  subst C
  apply heq_of_eq
  apply Equiv.ext;intro i;exact Subtype.ext (he i)

theorem tupleSource_right_inv (n:ℕ)
    (a:Σ E:ActualTupleMarkedCloud n,Fin n≃{z:Site//z∈E.val.val.2}):
    tupleSourceToOrdered n (orderedToTupleSource n a)=a:=by
  rcases a with ⟨E,e⟩
  have he:tupleSourceMarkedCloud n (orderedToTupleSource n ⟨E,e⟩)=E:=by
    apply Subtype.ext;apply Subtype.ext;apply Prod.ext
    · exact Prod.ext E.val.property.symm rfl
    · exact tupleCloud_ofOrdering E.val.val.2 e
  apply Sigma.ext he
  exact tupleOrdering_heq (congrArg (fun B:ActualTupleMarkedCloud n=>B.val.val.2) he) _ _ (fun _=>rfl)

def actualTupleSourceEquiv (n:ℕ):
    ActualTupleInjectiveSource n≃(Σ E:ActualTupleMarkedCloud n,Fin n≃{z:Site//z∈E.val.val.2}):=
  ⟨tupleSourceToOrdered n,orderedToTupleSource n,tupleSource_left_inv n,tupleSource_right_inv n⟩

#print axioms actualTupleEnergy_sourceBound
#print axioms actualTupleSourceEquiv
end
end ASEPTwoPin
