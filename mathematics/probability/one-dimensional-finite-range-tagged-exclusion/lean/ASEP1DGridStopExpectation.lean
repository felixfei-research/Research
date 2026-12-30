import ASEP1DGenericGridStop
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem gridAlive_measurable {α:Type*} [MeasurableSpace α] (good:ℕ→α→Prop)
    (n:ℕ) (hGood:∀i≤n,MeasurableSet {a|good i a}):
    MeasurableSet {a|gridAlive good n a}:=by
  have H:{a|gridAlive good n a}=⋂i:Finset.range (n+1),{a|good i a}:=by
    ext a
    simp only [Set.mem_setOf_eq,Set.mem_iInter,gridAlive]
    constructor
    · intro h i;exact h _ (by have hi:=Finset.mem_range.mp i.property;omega)
    · intro h i hi;exact h ⟨i,Finset.mem_range.mpr (by omega)⟩
  rw [H]
  apply MeasurableSet.iInter
  intro i
  exact hGood _ (by have hi:=Finset.mem_range.mp i.property;omega)
theorem gridStop_expectation {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (good:ℕ→α→Prop) (F H:ℕ→α→ℝ) (N:ℕ) (B:Set α) (hB:MeasurableSet B)
    (hGood:∀i≤N,MeasurableSet {a|good i a})
    (hF:∀i≤N,Integrable (F i) μ)
    (hD:∀i<N,(∫a in B∩{a|gridAlive good i a},F (i+1) a-F i a ∂μ)=∫a in B∩{a|gridAlive good i a},H i a ∂μ):
    (∫a in B,F (gridStop good N a) a-F 0 a ∂μ)=∑i∈Finset.range N,∫a in B∩{a|gridAlive good i a},H i a ∂μ:=by
  let f:=fun i a=>({a|gridAlive good i a}:Set α).indicator (fun a=>F (i+1) a-F i a) a
  have hf:∀i∈Finset.range N,Integrable (f i) (μ.restrict B):=by
    intro i hi
    have hi':i<N:=Finset.mem_range.mp hi
    exact ((hF (i+1) (by omega)).sub (hF i hi'.le)).integrableOn.indicator (gridAlive_measurable good i (fun j hj=>hGood j (hj.trans hi'.le)))
  have he:∀a,F (gridStop good N a) a-F 0 a=∑i∈Finset.range N,f i a:=by
    intro a
    rw [gridStop_telescoping]
    apply Finset.sum_congr rfl
    intro i hi
    unfold f
    rw [Set.indicator]
    rfl
  simp_rw [he]
  rw [integral_finset_sum _ hf]
  apply Finset.sum_congr rfl
  intro i hi
  have hi':i<N:=Finset.mem_range.mp hi
  unfold f
  rw [integral_indicator (gridAlive_measurable good i (fun j hj=>hGood j (hj.trans hi'.le))),Measure.restrict_restrict (gridAlive_measurable good i (fun j hj=>hGood j (hj.trans hi'.le))),Set.inter_comm]
  exact hD i hi'
#print axioms gridAlive_measurable
#print axioms gridStop_expectation
end
end ASEP1D
