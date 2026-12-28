import ASEPActualReferenceResolventFiber
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

abbrev ActualReferenceFiberEdge (n:ℕ):=Σ A:JointDegreeRep n,{e:Site×Site//e∈actualReferenceActiveEdges A.val.val.val}
abbrev ActualReferenceFiberBase (n:ℕ):={e:JointMarkedBase//e.val.2.card=n∧e.val.1∈actualReferenceActiveEdges e.val.2}

def actualReferenceFiberAnchor (n:ℕ) (a:ActualReferenceFiberEdge n):ActualReferenceFiberBase n:=by
  let e:MarkedEdge:=(a.2.val,a.1.val.val.val)
  refine ⟨jointMarkedBase e,?_,?_⟩
  · change (jointShiftCloud (-jointMarkedOffset e) e.2).card=n
    rw [jointShiftCloud_card];exact a.1.val.property
  · change actualReferenceEdgeShift (-jointMarkedOffset e) a.2.val∈actualReferenceActiveEdges
      (jointShiftCloud (-jointMarkedOffset e) a.1.val.val.val)
    rw [←actualReferenceActiveEdges_shift,Finset.mem_map]
    exact ⟨a.2.val,a.2.property,rfl⟩

theorem actualReferenceFiberAnchor_inj (n:ℕ):Function.Injective (actualReferenceFiberAnchor n):=by
  intro a b h
  rcases a with ⟨A,e⟩;rcases b with ⟨C,k⟩
  have hh:=congrArg (fun x:ActualReferenceFiberBase n=>x.val.val.2) h
  change jointShiftCloud (-jointIndex e.val.1.1 e.val.1.2) A.val.val.val=
    jointShiftCloud (-jointIndex k.val.1.1 k.val.1.2) C.val.val.val at hh
  obtain ⟨rfl,hp⟩:=jointCloudRep_unique n A C _ _ hh
  have hfull:=congrArg (fun x:ActualReferenceFiberBase n=>x.val.val.1) h
  change actualReferenceEdgeShift (-jointIndex e.val.1.1 e.val.1.2) e.val=
    actualReferenceEdgeShift (-jointIndex k.val.1.1 k.val.1.2) k.val at hfull
  rw [hp] at hfull
  have he:(e.val:Site×Site)=k.val:=(actualReferenceEdgeShiftEquiv _).injective hfull
  have hk:e=k:=Subtype.ext he
  subst k;rfl

theorem actualReferenceFiberAnchor_surj (n:ℕ) (hn:0<n):Function.Surjective (actualReferenceFiberAnchor n):=by
  intro b
  let B:=b.val.val.2
  let m:=b.val.val.1
  let C:DegreeCloud n:=⟨⟨B,Finset.card_pos.mp (by rw [b.property.1];exact hn)⟩,b.property.1⟩
  let q:=actualJointOrbitEquiv n C
  let p:=jointIndexEquiv.symm q.2
  have he:jointShiftCloud p q.1.val.val.val=B:=by
    rw [jointRep_assemble,Equiv.apply_symm_apply]
    exact congrArg (fun C:DegreeCloud n=>C.val.val) ((actualJointOrbitEquiv n).symm_apply_apply C)
  let e:Site×Site:=actualReferenceEdgeShift (-p) m
  have hm:m∈actualReferenceActiveEdges B:=b.property.2
  have hem:e∈actualReferenceActiveEdges q.1.val.val.val:=by
    rw [←he,←actualReferenceActiveEdges_shift] at hm
    obtain ⟨c,hc,hc'⟩:=Finset.mem_map.mp hm
    have h:actualReferenceEdgeShift p c=m:=hc'
    have he':e=c:=by
      change (actualReferenceEdgeShiftEquiv p).symm m=c
      rw [←h]
      exact (actualReferenceEdgeShiftEquiv p).symm_apply_apply c
    rwa [he']
  refine ⟨⟨q.1,⟨e,hem⟩⟩,?_⟩
  apply Subtype.ext;apply Subtype.ext
  have h0:m.1=(0,0):=b.val.property
  have he0:e.1=jointShiftSite (-p) (0,0):=by change jointShiftSite (-p) m.1=_;rw [h0]
  have hoff:jointMarkedOffset (e,q.1.val.val.val)= -p:=by
    change jointIndex e.1.1 e.1.2= -p
    rw [he0]
    funext i;fin_cases i <;> simp [jointShiftSite,verticalShiftSite,horizontalShiftSite,jointIndex]
  change jointMarkedShift (-jointMarkedOffset (e,q.1.val.val.val)) (e,q.1.val.val.val)=b.val.val
  rw [hoff,neg_neg]
  apply Prod.ext
  · change actualReferenceEdgeShift p e=m
    exact (actualReferenceEdgeShiftEquiv p).apply_symm_apply m
  · exact he

def actualReferenceFiberAnchorEquiv (n:ℕ) (hn:0<n):ActualReferenceFiberEdge n≃ActualReferenceFiberBase n:=
  Equiv.ofBijective (actualReferenceFiberAnchor n) ⟨actualReferenceFiberAnchor_inj n,actualReferenceFiberAnchor_surj n hn⟩

#print axioms actualReferenceFiberAnchorEquiv
end
end ASEPTwoPin
