import ASEP1DOrderReroot
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem palmOccupation_variable_measurable {α:Type*} [MeasurableSpace α] (η:α→ℤ→Bool) (x:α→ℤ)
    (hη:Measurable η) (hx:Measurable x):
    Measurable (fun a=>palmOccupation (η a) (x a)):=by
  intro A hA
  have he:(fun a=>palmOccupation (η a) (x a))⁻¹'A=⋃j:ℤ,(x⁻¹'{j})∩((fun a=>palmOccupation (η a) j)⁻¹'A):=by
    ext a;simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · intro H;exact ⟨x a,rfl,H⟩
    · rintro ⟨j,hj,H⟩;simpa only [hj] using H
  rw [he]
  exact MeasurableSet.iUnion fun j=>(hx (measurableSet_singleton _)).inter (((palmOccupation_eval_measurable j).comp hη) hA)
theorem orderPosition_variable_measurable {α:Type*} [MeasurableSpace α] (η:α→ℤ→Bool) (k:α→ℤ)
    (hη:Measurable η) (hk:Measurable k):Measurable (fun a=>orderPosition (η a) (k a)):=by
  intro A hA
  have he:(fun a=>orderPosition (η a) (k a))⁻¹'A=⋃j:ℤ,(k⁻¹'{j})∩((fun a=>orderPosition (η a) j)⁻¹'A):=by
    ext a;simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · intro H;exact ⟨k a,rfl,H⟩
    · rintro ⟨j,hj,H⟩;simpa only [hj] using H
  rw [he]
  exact MeasurableSet.iUnion fun j=>(hk (measurableSet_singleton _)).inter (((orderPosition_measurable j).comp hη) hA)
theorem orderReroot_variable_measurable {α:Type*} [MeasurableSpace α] (η:α→ℤ→Bool) (k:α→ℤ)
    (hη:Measurable η) (hk:Measurable k):Measurable (fun a=>orderReroot (η a) (k a)):=by
  apply measurable_pi_iff.mpr
  intro x
  exact palmOccupation_variable_measurable η (fun a=>orderPosition (η a) (k a)+unsqueeze x) hη
    ((orderPosition_variable_measurable η k hη hk).add measurable_const)
#print axioms palmOccupation_variable_measurable
#print axioms orderPosition_variable_measurable
#print axioms orderReroot_variable_measurable
end
end ASEP1D
