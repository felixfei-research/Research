import MakChartCountMeas
open Filter Finset MeasureTheory Set
open scoped ENNReal Topology
namespace MakWindow
open WiredTransfer
variable {Ω : Type*} [MeasurableSpace Ω]

structure SampledPrimitiveMeas {V E : Type*} [DecidableEq V] [DecidableEq E]
    (X : SampledNetworkView Ω V E) : Prop where
  root : ∀ x,MeasurableSet {ω | X.o ω=x}
  code : ∀ x z,MeasurableSet {ω | X.code ω x=z}
  head : ∀ f v,MeasurableSet {ω | (X.N ω).head f=v}
  tail : ∀ f v,MeasurableSet {ω | (X.N ω).tail f=v}
  mark : ∀ f,Measurable (fun ω => X.marks ω f)
  label : ∀ f,Measurable (fun ω => X.label ω f)
  pairCost : ∀ p,Measurable (fun ω => X.pairCost ω p)

namespace SampledPrimitiveMeas
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Countable V] [Countable E]
variable {X : SampledNetworkView Ω V E} (h : SampledPrimitiveMeas X)
include h

theorem cost_meas (S : ℝ) (x y : V) :
    MeasurableSet {ω | costAdj (X.N ω) (X.label ω) S x y} := by
  have he : {ω | costAdj (X.N ω) (X.label ω) S x y} =
      ⋃ f : E, (({ω | (X.N ω).head f=x}∩{ω | (X.N ω).tail f=y})∪
        ({ω | (X.N ω).head f=y}∩{ω | (X.N ω).tail f=x}))∩{ω | X.label ω f≤S} := by
    ext ω
    simp [costAdj,endpoints]
  rw [he]
  exact MeasurableSet.iUnion fun f => (((h.head f x).inter (h.tail f y)).union
    ((h.head f y).inter (h.tail f x))).inter (measurableSet_le (h.label f) measurable_const)

theorem root_bad_meas (S : ℕ) (v : V) : MeasurableSet {ω | X.rootBad S ω v} := by
  have he : {ω | X.rootBad S ω v} =
      ⋃ f : E, (({ω | (X.N ω).head f=v}∪{ω | (X.N ω).tail f=v})∩
         {ω | X.marks ω f=true})∩{ω | (S:ℝ)<X.label ω f} := by
    ext ω
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_iUnion,Set.mem_setOf_eq,SampledNetworkView.rootBad]
    exact ⟨fun ⟨f,a,b,c⟩ => ⟨f,⟨a,b⟩,c⟩,fun ⟨f,⟨a,b⟩,c⟩ => ⟨f,a,b,c⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun f => ((((h.head f v).union (h.tail f v)).inter
      (h.mark f (measurableSet_singleton true)))).inter (measurableSet_lt measurable_const (h.label f))

theorem bad_meas (j a S : ℕ) : MeasurableSet {ω | X.bad j a S ω} := by
  have he : {ω | X.bad j a S ω} =
      ⋃ v : V,{ω | Near (costAdj (X.N ω) (X.label ω) a) (X.o ω) j v} ∩ {ω | X.rootBad S ω v} := by
    ext ω
    simp [SampledNetworkView.bad,SampledNetworkView.rootBad]
  rw [he]
  exact MeasurableSet.iUnion fun v =>
    (near_random_measurable X.o _ h.root (h.cost_meas a) j v).inter (h.root_bad_meas S v)

theorem full_test_meas (r : ℕ) (Ψ : (Q : BondShape)→(FiberIndex Q→ℝ)→ℝ)
    (hΨ : ∀ q,Continuous (Ψ q)) :
    Measurable (X.test r Ψ) :=
  measurable_full_sampled_test X r h.root h.code h.head h.tail h.mark h.pairCost Ψ hΨ

end SampledPrimitiveMeas
end MakWindow
