import ASEPActualFiberEuclideanGap
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

abbrev ActualAnchoredPair (n:ℕ):={q:Site×Finset Site//q.1≠(0,0)∧q.2.card=n∧(0,0)∈q.2∧q.1∈q.2}
abbrev ActualFiberOrderedPair (n:ℕ):=Σ A:JointDegreeRep n,{pq:Site×Site//pq.1∈A.val.val.val∧pq.2∈A.val.val.val∧pq.1≠pq.2}

theorem jointShiftSite_inj (p:Fin 2→ℤ):Function.Injective (jointShiftSite p):=by
  intro a b h
  apply Prod.ext
  · have hh:=congrArg Prod.fst h
    simp [jointShiftSite,horizontalShiftSite,verticalShiftSite] at hh;exact hh
  · have hh:=congrArg Prod.snd h
    simp [jointShiftSite,horizontalShiftSite,verticalShiftSite] at hh;exact hh

def actualAnchorPair (n:ℕ) (a:ActualFiberOrderedPair n):ActualAnchoredPair n:=by
  let p:=a.2.val.1
  let q:=a.2.val.2
  let k:Fin 2→ℤ:= -jointIndex p.1 p.2
  refine ⟨(jointShiftSite k q,jointShiftCloud k a.1.val.val.val),?_⟩
  refine ⟨?_,(jointShiftCloud_card _ _).trans a.1.val.property,?_,?_⟩
  · intro h
    have hp:jointShiftSite k p=(0,0):=jointMarkedOffset_advance p
    have hq:=jointShiftSite_inj k (h.trans hp.symm)
    exact a.2.property.2.2 hq.symm
  · exact (jointShiftCloud_mem k _ _).2 ⟨p,a.2.property.1,jointMarkedOffset_advance p⟩
  · exact (jointShiftCloud_mem k _ _).2 ⟨q,a.2.property.2.1,rfl⟩

theorem actualAnchorPair_inj (n:ℕ):Function.Injective (actualAnchorPair n):=by
  intro a b h
  rcases a with ⟨A,p⟩;rcases b with ⟨C,q⟩
  have hh:=congrArg (fun e:ActualAnchoredPair n=>e.val.2) h
  change jointShiftCloud (-jointIndex p.val.1.1 p.val.1.2) A.val.val.val=
    jointShiftCloud (-jointIndex q.val.1.1 q.val.1.2) C.val.val.val at hh
  obtain ⟨rfl,hk⟩:=jointCloudRep_unique n A C _ _ hh
  have h0:=congrFun hk 0;have h1:=congrFun hk 1
  change -p.val.1.1= -q.val.1.1 at h0
  change -p.val.1.2= -q.val.1.2 at h1
  have hp:p.val.1=q.val.1:=Prod.ext (by omega) (by omega)
  have hs:=congrArg (fun e:ActualAnchoredPair n=>e.val.1) h
  change jointShiftSite (-jointIndex p.val.1.1 p.val.1.2) p.val.2=
    jointShiftSite (-jointIndex q.val.1.1 q.val.1.2) q.val.2 at hs
  rw [hk] at hs
  have hq:=jointShiftSite_inj _ hs
  have he:p=q:=Subtype.ext (Prod.ext hp hq)
  subst q;rfl

theorem jointShiftSite_add (p q:Fin 2→ℤ) (x:Site):
    jointShiftSite p (jointShiftSite q x)=jointShiftSite (q+p) x:=by
  simp [jointShiftSite,verticalShiftSite,horizontalShiftSite,Pi.add_apply,add_assoc]

theorem jointShiftSite_zero (x:Site):jointShiftSite 0 x=x:=by
  simp [jointShiftSite,verticalShiftSite,horizontalShiftSite]

theorem actualAnchorPair_surj (n:ℕ) (_hn:0<n):Function.Surjective (actualAnchorPair n):=by
  intro a
  let B:=a.val.2
  let C:DegreeCloud n:=⟨⟨B,⟨(0,0),a.property.2.2.1⟩⟩,a.property.2.1⟩
  let q:=actualJointOrbitEquiv n C
  let k:=jointIndexEquiv.symm q.2
  have he:jointShiftCloud k q.1.val.val.val=B:=by
    rw [jointRep_assemble,Equiv.apply_symm_apply]
    exact congrArg (fun C:DegreeCloud n=>C.val.val) ((actualJointOrbitEquiv n).symm_apply_apply C)
  obtain ⟨p,hp,hp0⟩:=(jointShiftCloud_mem k q.1.val.val.val (0,0)).1 (he.symm ▸ a.property.2.2.1)
  obtain ⟨r,hr,hr0⟩:=(jointShiftCloud_mem k q.1.val.val.val a.val.1).1 (he.symm ▸ a.property.2.2.2)
  have hpr:p≠r:=by intro h;subst r;exact a.property.1 (hr0.symm.trans hp0)
  refine ⟨⟨q.1,⟨(p,r),hp,hr,hpr⟩⟩,?_⟩
  have hk:k= -jointIndex p.1 p.2:=by
    have h0:=congrArg Prod.fst hp0;have h1:=congrArg Prod.snd hp0
    change p.1+k 0=0 at h0
    change p.2+k 1=0 at h1
    funext i;fin_cases i
    · change k 0= -p.1;omega
    · change k 1= -p.2;omega
  apply Subtype.ext
  exact Prod.ext (by change jointShiftSite (-jointIndex p.1 p.2) r=a.val.1;rw [←hk,hr0])
    (by change jointShiftCloud (-jointIndex p.1 p.2) _=B;rw [←hk,he])

def actualAnchorPairEquiv (n:ℕ) (hn:0<n):ActualFiberOrderedPair n≃ActualAnchoredPair n:=
  Equiv.ofBijective (actualAnchorPair n) ⟨actualAnchorPair_inj n,actualAnchorPair_surj n hn⟩

#print axioms actualAnchorPairEquiv
end
end ASEPTwoPin
