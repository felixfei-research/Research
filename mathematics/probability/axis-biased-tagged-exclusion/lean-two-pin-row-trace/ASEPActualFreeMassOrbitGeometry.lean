import ASEPActualReferencePhysicalBallisticFull
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

abbrev ActualAnchoredInjectiveTuple {n:ℕ} (i:Fin n):={x:Fin n→Site//Function.Injective x∧x i=(0,0)}
abbrev ActualCanonicalTupleOrder (n:ℕ):=Σ A:JointDegreeRep n,Fin n≃{z:Site//z∈A.val.val.val}

theorem tupleJointShift_add' {n:ℕ} (p q:Fin 2→ℤ) (x:Fin n→Site):
    tupleJointShift p (tupleJointShift q x)=tupleJointShift (q+p) x:=by
  funext i
  exact jointShiftSite_add p q (x i)

theorem tupleJointShift_zero' {n:ℕ} (x:Fin n→Site):tupleJointShift 0 x=x:=by
  funext i
  exact jointShiftSite_zero (x i)

def actualCanonicalTupleAnchor (n:ℕ) (i:Fin n) (a:ActualCanonicalTupleOrder n):ActualAnchoredInjectiveTuple i:=by
  let x:Fin n→Site:=fun j=>(a.2 j).val
  let k:Fin 2→ℤ:= -jointIndex (x i).1 (x i).2
  refine ⟨tupleJointShift k x,(tupleJointShift_inj_iff k x).2 (fun j l h=>a.2.injective (Subtype.ext h)),?_⟩
  exact jointMarkedOffset_advance (x i)

theorem actualCanonicalTupleAnchor_inj (n:ℕ) (i:Fin n):Function.Injective (actualCanonicalTupleAnchor n i):=by
  rintro ⟨A,e⟩ ⟨B,d⟩ h
  let x:Fin n→Site:=fun j=>(e j).val
  let y:Fin n→Site:=fun j=>(d j).val
  let p:Fin 2→ℤ:= -jointIndex (x i).1 (x i).2
  let q:Fin 2→ℤ:= -jointIndex (y i).1 (y i).2
  have he:=congrArg Subtype.val h
  change tupleJointShift p x=tupleJointShift q y at he
  have hc:=congrArg tupleCloud he
  rw [tupleCloud_jointShift,tupleCloud_jointShift] at hc
  change jointShiftCloud p (tupleCloud (fun j=>(e j).val))=jointShiftCloud q (tupleCloud (fun j=>(d j).val)) at hc
  rw [tupleCloud_ofOrdering,tupleCloud_ofOrdering] at hc
  obtain ⟨rfl,hpq⟩:=jointCloudRep_unique n A B p q hc
  rw [←hpq] at he
  have hxy:=congrArg (tupleJointShift (-p)) he
  rw [tupleJointShift_add',tupleJointShift_add',add_neg_cancel,tupleJointShift_zero',tupleJointShift_zero'] at hxy
  have ed:e=d:=by
    apply Equiv.ext;intro j
    apply Subtype.ext
    exact congrFun hxy j
  subst d;rfl

theorem actualCanonicalTupleAnchor_surj (n:ℕ) (hn:0<n) (i:Fin n):Function.Surjective (actualCanonicalTupleAnchor n i):=by
  intro a
  let B:=tupleCloud a.val
  have hB:B.card=n:=tupleCloud_card a.val a.property.1
  let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [hB];exact hn)⟩,hB⟩
  let q:=actualJointOrbitEquiv n C
  let p:=jointIndexEquiv.symm q.2
  have he:jointShiftCloud p q.1.val.val.val=B:=by
    rw [jointRep_assemble,Equiv.apply_symm_apply]
    exact congrArg (fun C:DegreeCloud n=>C.val.val) ((actualJointOrbitEquiv n).symm_apply_apply C)
  let x:=tupleJointShift (-p) a.val
  have hx:Function.Injective x:=(tupleJointShift_inj_iff (-p) a.val).2 a.property.1
  have hc:tupleCloud x=q.1.val.val.val:=by
    unfold x
    rw [tupleCloud_jointShift,←show B=tupleCloud a.val from rfl,←he,jointShiftCloud_add,add_neg_cancel,jointShiftCloud_zero']
  let e:Fin n≃{z:Site//z∈q.1.val.val.val}:=Equiv.ofBijective
    (fun j=>⟨x j,by rw [←hc];exact (tupleCloud_mem x _).2 ⟨j,rfl⟩⟩)
    ⟨fun j l h=>hx (congrArg Subtype.val h),fun z=>by
      have hz:z.val∈tupleCloud x:=hc.symm ▸ z.property
      obtain ⟨j,hj⟩:=(tupleCloud_mem x _).1 hz
      exact ⟨j,Subtype.ext hj⟩⟩
  have heval:∀ j,(e j).val=x j:=fun _=>rfl
  refine ⟨⟨q.1,e⟩,?_⟩
  have ha0:a.val i=(0,0):=a.property.2
  have hp:-jointIndex (x i).1 (x i).2=p:=by
    change -jointIndex (jointShiftSite (-p) (a.val i)).1 (jointShiftSite (-p) (a.val i)).2=p
    rw [ha0]
    funext j;fin_cases j <;> simp [jointShiftSite,verticalShiftSite,horizontalShiftSite,jointIndex]
  apply Subtype.ext
  change tupleJointShift (-jointIndex (e i).val.1 (e i).val.2) (fun j=>(e j).val)=a.val
  simp_rw [heval]
  rw [hp]
  unfold x
  rw [tupleJointShift_add',neg_add_cancel,tupleJointShift_zero']

def actualCanonicalTupleAnchorEquiv (n:ℕ) (hn:0<n) (i:Fin n):ActualCanonicalTupleOrder n≃ActualAnchoredInjectiveTuple i:=
  Equiv.ofBijective (actualCanonicalTupleAnchor n i) ⟨actualCanonicalTupleAnchor_inj n i,actualCanonicalTupleAnchor_surj n hn i⟩

#print axioms actualCanonicalTupleAnchorEquiv
end
end ASEPTwoPin
