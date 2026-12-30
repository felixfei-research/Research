import ASEP1DLabBackwardFutureProduct
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
abbrev LabTimedEvent:=NNReal×Set (ℤ→Bool)
def labFutureEvent (l:List LabTimedEvent):Set LabTrajectory:={a | ∀x∈l,a x.1∈x.2}
def labFutureEvents (t:NNReal):Set (Set LabTrajectory):=
  {A | ∃l:List LabTimedEvent,(∀x∈l,t≤x.1)∧(∀x∈l,MeasurableSet x.2)∧A=labFutureEvent l}
def labFuture (t:NNReal):MeasurableSpace LabTrajectory:=MeasurableSpace.generateFrom (labFutureEvents t)
theorem labFutureEvent_measurable (l:List LabTimedEvent) (hm:∀x∈l,MeasurableSet x.2):
    MeasurableSet (labFutureEvent l):=by
  induction l with
  | nil=>simp [labFutureEvent]
  | cons x l ih=>
    have hx:MeasurableSet x.2:=hm x List.mem_cons_self
    have hml:∀y∈l,MeasurableSet y.2:=fun y hy=>hm y (List.mem_cons_of_mem _ hy)
    have he:labFutureEvent (x::l)=(fun a:LabTrajectory=>a x.1) ⁻¹' x.2∩labFutureEvent l:=by ext a;simp [labFutureEvent]
    rw [he]
    exact (hx.preimage (measurable_pi_apply x.1)).inter (ih hml)
theorem labFutureEvents_pi (t:NNReal):IsPiSystem (labFutureEvents t):=by
  intro A hA B hB _
  obtain ⟨l,hl,hm,rfl⟩:=hA
  obtain ⟨k,hk,hkm,rfl⟩:=hB
  refine ⟨l++k,?_,?_,?_⟩
  · intro x hx;rcases List.mem_append.mp hx with h|h;exact hl x h;exact hk x h
  · intro x hx;rcases List.mem_append.mp hx with h|h;exact hm x h;exact hkm x h
  · ext a
    change ((∀x∈l,a x.1∈x.2)∧(∀x∈k,a x.1∈x.2))↔∀x∈l++k,a x.1∈x.2
    constructor
    · intro H x hx
      rcases List.mem_append.mp hx with h|h
      · exact H.1 x h
      · exact H.2 x h
    · intro H
      exact ⟨fun x hx=>H x (List.mem_append.mpr (Or.inl hx)),fun x hx=>H x (List.mem_append.mpr (Or.inr hx))⟩
theorem labFuture_le (t:NNReal):labFuture t≤(MeasurableSpace.pi:MeasurableSpace LabTrajectory):=by
  apply MeasurableSpace.generateFrom_le
  intro A hA
  obtain ⟨l,_,hm,rfl⟩:=hA
  exact labFutureEvent_measurable l hm
theorem labFuture_eval (t u:NNReal) (hu:t≤u):
    @Measurable _ _ (labFuture t) _ (fun a:LabTrajectory=>a u):=by
  intro A hA
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨[(u,A)],?_,?_,?_⟩
  · simpa using hu
  · simpa using hA
  · ext a;simp [labFutureEvent]
theorem labFuture_minimal (t:NNReal) (m:MeasurableSpace LabTrajectory)
    (h:∀u:NNReal,t≤u→@Measurable _ _ m _ (fun a:LabTrajectory=>a u)):labFuture t≤m:=by
  letI:MeasurableSpace LabTrajectory:=m
  apply MeasurableSpace.generateFrom_le
  intro A hA
  obtain ⟨l,ht,hm,rfl⟩:=hA
  induction l with
  | nil=>simp [labFutureEvent]
  | cons x l ih=>
    have hx:MeasurableSet x.2:=hm x List.mem_cons_self
    have hml:∀y∈l,MeasurableSet y.2:=fun y hy=>hm y (List.mem_cons_of_mem _ hy)
    have htl:∀y∈l,t≤y.1:=fun y hy=>ht y (List.mem_cons_of_mem _ hy)
    have he:labFutureEvent (x::l)=(fun a:LabTrajectory=>a x.1) ⁻¹' x.2∩labFutureEvent l:=by ext a;simp [labFutureEvent]
    rw [he]
    exact (hx.preimage (h x.1 (ht x List.mem_cons_self))).inter (ih htl hml)
#print axioms labFutureEvent_measurable
#print axioms labFutureEvents_pi
#print axioms labFuture_le
#print axioms labFuture_eval
#print axioms labFuture_minimal
end
end ASEP1D
