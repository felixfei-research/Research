import ASEPActualFiberPairMass
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

abbrev ActualPairActive (n:ℕ):={e:MarkedEdge//neighbor e.1.1 e.1.2∧e.2.card=n∧(0,0)∈e.2∧e.1.1∈e.2∧e.1.2∉e.2∧e.1.1≠(0,0)∧e.1.2≠(0,0)}
abbrev ActualMarkedSpectator:=Σ E:JointMarkedBase,{s:Site//s∈E.val.2.erase (0,0)}

theorem jointMarkedBase_active (n:ℕ) (e:ActualPairActive n):
    (0,0)∈(jointMarkedBase e.val).val.2:=by
  change (0,0)∈jointShiftCloud (-jointMarkedOffset e.val) e.val.2
  exact (jointShiftCloud_mem _ _ _).2 ⟨e.val.1.1,e.property.2.2.2.1,jointMarkedOffset_advance _⟩

def actualPairSpectator (n:ℕ) (e:ActualPairActive n):ActualMarkedSpectator:=by
  let E:=jointMarkedBase e.val
  let k:= -jointMarkedOffset e.val
  let s:=jointShiftSite k (0,0)
  refine ⟨E,⟨s,Finset.mem_erase.mpr ⟨?_,?_⟩⟩⟩
  · intro h
    have hp:jointShiftSite k e.val.1.1=(0,0):=jointMarkedOffset_advance _
    have he:=jointShiftSite_inj k (hp.trans h.symm)
    exact e.property.2.2.2.2.2.1 he
  · exact (jointShiftCloud_mem k e.val.2 s).2 ⟨(0,0),e.property.2.2.1,rfl⟩

theorem actualPairSpectator_inj (n:ℕ):Function.Injective (actualPairSpectator n):=by
  intro e f h
  have he:jointMarkedBase e.val=jointMarkedBase f.val:=congrArg Sigma.fst h
  have hs:jointShiftSite (-jointMarkedOffset e.val) (0,0)=jointShiftSite (-jointMarkedOffset f.val) (0,0):=
    congrArg (fun a:ActualMarkedSpectator=>a.2.val) h
  have h0:=congrArg Prod.fst hs;have h1:=congrArg Prod.snd hs
  have hk:jointMarkedOffset e.val=jointMarkedOffset f.val:=by
    change 0+ -(jointMarkedOffset e.val) 0=0+ -(jointMarkedOffset f.val) 0 at h0
    change 0+ -(jointMarkedOffset e.val) 1=0+ -(jointMarkedOffset f.val) 1 at h1
    funext i;fin_cases i
    · change jointMarkedOffset e.val 0=jointMarkedOffset f.val 0;omega
    · change jointMarkedOffset e.val 1=jointMarkedOffset f.val 1;omega
  apply Subtype.ext
  exact actualJointMarkedOrbitEquiv.injective (Prod.ext he hk)

#print axioms actualPairSpectator_inj
end
end ASEPTwoPin
