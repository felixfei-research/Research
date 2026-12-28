import ASEPActualCompletedFixedBond
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem above_jointShift (k:Fin 2→ℤ) (p q:Site):
    above (jointShiftSite k p) (jointShiftSite k q)↔above p q:=by
  unfold above jointShiftSite verticalShiftSite horizontalShiftSite
  simp

theorem ty_jointShift (k:Fin 2→ℤ) (p:Site):ty (jointShiftSite k p)=jointShiftSite k (ty p):=by
  unfold ty jointShiftSite verticalShiftSite horizontalShiftSite
  simp [add_right_comm]

theorem vAdvance_jointShift (k:Fin 2→ℤ) (p q:Site):
    vAdvance (jointShiftSite k q) (jointShiftSite k p)=jointShiftSite k (vAdvance q p):=by
  unfold vAdvance
  rw [above_jointShift]
  split_ifs
  · exact ty_jointShift k p
  · rfl

theorem jointShiftCloud_mem (k:Fin 2→ℤ) (B:Finset Site) (p:Site):
    p∈jointShiftCloud k B↔∃ q∈B,jointShiftSite k q=p:=by
  unfold jointShiftCloud jointShiftSite verticalShiftCloud horizontalShiftCloud
  rw [Finset.map_map]
  exact Finset.mem_map

theorem vCloudCut_jointShift (k:Fin 2→ℤ) (p:Site) (B:Finset Site):
    vCloudCut (jointShiftSite k p) (jointShiftCloud k B)=jointShiftCloud k (vCloudCut p B):=by
  ext q
  constructor
  · intro h
    obtain ⟨r,hr,rfl⟩:=Finset.mem_map.mp h
    obtain ⟨s,hs,rfl⟩:=(jointShiftCloud_mem k B r).1 hr
    change vAdvance (jointShiftSite k p) (jointShiftSite k s) ∈ _
    rw [vAdvance_jointShift]
    exact (jointShiftCloud_mem k (vCloudCut p B) _).2 ⟨vAdvance p s,Finset.mem_map.mpr ⟨s,hs,rfl⟩,rfl⟩
  · intro h
    obtain ⟨r,hr,rfl⟩:=(jointShiftCloud_mem k (vCloudCut p B) q).1 h
    obtain ⟨s,hs,rfl⟩:=Finset.mem_map.mp hr
    exact Finset.mem_map.mpr ⟨jointShiftSite k s,(jointShiftCloud_mem k B _).2 ⟨s,hs,rfl⟩,vAdvance_jointShift k s p⟩

theorem jointMarkedOffset_advance (p:Site):jointShiftSite (-jointIndex p.1 p.2) p=(0,0):=by
  simp [jointIndex,jointShiftSite,verticalShiftSite,horizontalShiftSite]

theorem jointCloudRep_unique (n:ℕ) (A C:JointDegreeRep n) (p q:Fin 2→ℤ)
    (h:jointShiftCloud p A.val.val.val=jointShiftCloud q C.val.val.val):A=C ∧ p=q:=by
  have he:(actualJointOrbitEquiv n).symm (A,jointIndexEquiv p)=(actualJointOrbitEquiv n).symm (C,jointIndexEquiv q):=
    Subtype.ext (Subtype.ext h)
  have hh: (A,jointIndexEquiv p)=(C,jointIndexEquiv q):=(actualJointOrbitEquiv n).symm.injective he
  exact ⟨congrArg Prod.fst hh,jointIndexEquiv.injective (congrArg Prod.snd hh)⟩

abbrev ActualVerticalFiberMove (n:ℕ):=Σ A:JointDegreeRep n,{p:Site//p∈A.val.val.val}

def actualVerticalFiberMarked (n:ℕ) (a:ActualVerticalFiberMove n):JointMarkedBase:=
  jointMarkedBase ((a.2.val,ty a.2.val),vCloudCut a.2.val a.1.val.val.val)

theorem actualVerticalFiberMarked_inj (n:ℕ):Function.Injective (actualVerticalFiberMarked n):=by
  intro a b h
  rcases a with ⟨A,p⟩
  rcases b with ⟨C,q⟩
  have hh:=congrArg (fun e:JointMarkedBase=>e.val.2) h
  change jointShiftCloud (-jointIndex p.val.1 p.val.2) (vCloudCut p.val A.val.val.val)=
    jointShiftCloud (-jointIndex q.val.1 q.val.2) (vCloudCut q.val C.val.val.val) at hh
  rw [←vCloudCut_jointShift,←vCloudCut_jointShift,jointMarkedOffset_advance,jointMarkedOffset_advance] at hh
  have H:=congrArg (vCloudUndo (0,0)) hh
  rw [vCloudUndo_cut,vCloudUndo_cut] at H
  have he:=jointCloudRep_unique n A C (-jointIndex p.val.1 p.val.2) (-jointIndex q.val.1 q.val.2) H
  obtain ⟨rfl,he⟩:=he
  have h1:=congrFun he 0
  have h2:=congrFun he 1
  change -p.val.1= -q.val.1 at h1
  change -p.val.2= -q.val.2 at h2
  have hp:p=q:=Subtype.ext (Prod.ext (by omega) (by omega))
  subst q;rfl

#print axioms vCloudCut_jointShift
#print axioms actualVerticalFiberMarked_inj
end
end ASEPTwoPin
