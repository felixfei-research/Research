import MakSampledObservedLaw
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
local instance : MeasurableSpace BondShape := ⊤
local instance : MeasurableSingletonClass BondShape := ⟨fun _ => trivial⟩
variable {Ω : Type*} [MeasurableSpace Ω]

theorem chart_count_measurable (Q : Ω→BondShape) (hQ : Measurable Q)
    (m : (q : BondShape)→Ω→FiberIndex q→Bool)
    (hm : ∀ q i,Measurable (fun ω => m q ω i)) :
    Measurable (fun ω => chartMarkedRootTest (Q ω) (m (Q ω) ω) []) := by
  classical
  intro A hA
  have he : (fun ω => chartMarkedRootTest (Q ω) (m (Q ω) ω) []) ⁻¹' A =
      ⋃ q : BondShape,({ω | Q ω=q} ∩ (fun ω => chartMarkedRootTest q (m q ω) []) ⁻¹' A) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨Q ω,rfl,h⟩,fun ⟨q,he,h⟩ => he.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => (hQ (measurableSet_singleton q)).inter
    (((measurable_of_countable (fun σ : FiberIndex q→Bool => chartMarkedRootTest q σ [])).comp
      (measurable_pi_lambda _ (hm q))) hA)

end MakWindow
