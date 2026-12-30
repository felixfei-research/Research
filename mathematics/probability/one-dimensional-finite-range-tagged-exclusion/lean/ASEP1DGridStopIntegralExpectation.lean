import ASEP1DGridStoppingGeneratorError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem gridStopPrefix_expectation {α:Type*} [MeasurableSpace α] (μ:Measure α)
    (good:ℕ→α→Prop) (f:ℕ→α→ℝ) (N:ℕ) (B:Set α)
    (hGood:∀i≤N,MeasurableSet {a|good i a}) (hF:∀i<N,Integrable (f i) μ):
    (∫a in B,∑i∈Finset.range (gridStop good N a),f i a ∂μ)=
      ∑i∈Finset.range N,∫a in B∩{a|gridAlive good i a},f i a ∂μ:=by
  let g:=fun i a=>({a|gridAlive good i a}:Set α).indicator (f i) a
  have he:∀a,∑i∈Finset.range (gridStop good N a),f i a=∑i∈Finset.range N,g i a:=by
    intro a
    rw [←gridStopPrefixSum good f]
    rfl
  have hg:∀i∈Finset.range N,Integrable (g i) (μ.restrict B):=by
    intro i hi
    have hi':i<N:=Finset.mem_range.mp hi
    exact (hF i hi').integrableOn.indicator (gridAlive_measurable good i (fun j hj=>hGood j (hj.trans hi'.le)))
  simp_rw [he]
  rw [integral_finset_sum _ hg]
  apply Finset.sum_congr rfl
  intro i hi
  have h:=gridAlive_measurable good i (fun j hj=>hGood j (hj.trans (Finset.mem_range.mp hi).le))
  unfold g
  rw [integral_indicator h,Measure.restrict_restrict h,Set.inter_comm]
theorem gridStopPrefix_integrable {α:Type*} [MeasurableSpace α] (μ:Measure α)
    (good:ℕ→α→Prop) (f:ℕ→α→ℝ) (N:ℕ)
    (hGood:∀i≤N,MeasurableSet {a|good i a}) (hF:∀i<N,Integrable (f i) μ):
    Integrable (fun a=>∑i∈Finset.range (gridStop good N a),f i a) μ:=by
  have h:=integrable_finset_sum (Finset.range N) (f:=fun i=>({a|gridAlive good i a}:Set α).indicator (f i)) (fun i hi=>
    (hF i (Finset.mem_range.mp hi)).indicator (gridAlive_measurable good i (fun j hj=>hGood j (hj.trans (Finset.mem_range.mp hi).le))))
  apply h.congr
  exact Eventually.of_forall fun a=>gridStopPrefixSum good f N a
#print axioms gridStopPrefix_expectation
#print axioms gridStopPrefix_integrable
end
end ASEP1D
