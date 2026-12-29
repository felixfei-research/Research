import ASEPFiniteRangeCycleAbsolutePhysicalSwap
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCycleTagIndices {ι:Type*} [Fintype ι] (a:ASEPFiniteRangeCycleState ι):Finset ι:=
  Finset.univ.filter (fun i=>a i=2)

theorem asepFiniteRangeCycleTagCardOne {ι:Type*} [Fintype ι] (a:ASEPFiniteRangeCycleState ι):
    (asepFiniteRangeCycleTagIndices a).card=1↔∃!i,a i=2:=by
  constructor
  · intro h
    obtain ⟨i,H⟩:=Finset.card_eq_one.mp h
    refine ⟨i,?_,fun j hj=>?_⟩
    · have hi:i∈asepFiniteRangeCycleTagIndices a:=by rw [H];simp
      simpa [asepFiniteRangeCycleTagIndices] using hi
    · have hj':j∈asepFiniteRangeCycleTagIndices a:=by simp [asepFiniteRangeCycleTagIndices,hj]
      simpa [H] using hj'
  · rintro ⟨i,hi,H⟩
    apply Finset.card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    simp only [asepFiniteRangeCycleTagIndices,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨H j,fun he=>he.symm ▸ hi⟩

def asepFiniteRangeCycleTagIndex {ι:Type*} [Fintype ι] (a:ASEPFiniteRangeCycleState ι)
    (ha:(asepFiniteRangeCycleTagIndices a).card=1):ι:=
  (asepFiniteRangeCycleTagCardOne a |>.mp ha).choose

theorem asepFiniteRangeCycleTagIndexExact {ι:Type*} [Fintype ι] (a:ASEPFiniteRangeCycleState ι)
    (ha:(asepFiniteRangeCycleTagIndices a).card=1) (j:ι):
    a j=2↔j=asepFiniteRangeCycleTagIndex a ha:=by
  have H:∃!i,a i=2:=(asepFiniteRangeCycleTagCardOne a).mp ha
  exact ⟨H.choose_spec.2 j,fun h=>h.symm ▸ H.choose_spec.1⟩

theorem asepFiniteRangeCycleTagIndexSwap {ι:Type*} [Fintype ι] [DecidableEq ι] (e:ι≃ι) (i:ι) (a:ASEPFiniteRangeCycleState ι)
    (ha:(asepFiniteRangeCycleTagIndices a).card=1)
    (hb:(asepFiniteRangeCycleTagIndices (asepFiniteRangeCycleSwap e i a)).card=1):
    asepFiniteRangeCycleTagIndex (asepFiniteRangeCycleSwap e i a) hb=Equiv.swap i (e i) (asepFiniteRangeCycleTagIndex a ha):=by
  symm
  apply (asepFiniteRangeCycleTagIndexExact _ hb _).mp
  unfold asepFiniteRangeCycleSwap
  rw [Function.comp_apply,Equiv.swap_apply_self]
  exact (asepFiniteRangeCycleTagIndexExact _ ha _).mpr rfl

#print axioms asepFiniteRangeCycleTagCardOne
#print axioms asepFiniteRangeCycleTagIndexExact
#print axioms asepFiniteRangeCycleTagIndexSwap
end
end ASEPTwoPin
