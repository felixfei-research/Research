import ASEP1DAmbientRateMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1000000
theorem intervalIntegral_double_sum {α β:Type*} (A:Finset α) (B:Finset β) (g:α→β→ℝ→ℝ) (s t:ℝ)
    (h:∀i∈A,∀j∈B,IntervalIntegrable (g i j) volume s t):
    (∫v in s..t,∑i∈A,∑j∈B,g i j v)=∑i∈A,∑j∈B,∫v in s..t,g i j v:=by
  have hSum:∀i∈A,IntervalIntegrable (fun v=>∑j∈B,g i j v) volume s t:=by
    intro i hi
    have he:(fun v=>∑j∈B,g i j v)=∑j∈B,g i j:=by funext v;rw [Finset.sum_apply]
    rw [he];exact IntervalIntegrable.sum B (h i hi)
  calc
    _=∑i∈A,(∫v in s..t,∑j∈B,g i j v):=intervalIntegral.integral_finset_sum hSum
    _=_:=Finset.sum_congr rfl (fun i hi=>intervalIntegral.integral_finset_sum (h i hi))
theorem integral_double_sum_match {Ω α β:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (E:Set Ω) (A:Finset α) (B:Finset β)
    (f g:α→β→Ω→ℝ)
    (hf:∀i∈A,∀j∈B,Integrable (f i j) μ) (hg:∀i∈A,∀j∈B,Integrable (g i j) μ)
    (he:∀i∈A,∀j∈B,(∫a in E,f i j a ∂μ)=∫a in E,g i j a ∂μ):
    Integrable (fun a=>∑i∈A,∑j∈B,f i j a) μ∧
    (∫a in E,∑i∈A,∑j∈B,f i j a ∂μ)=∫a in E,∑i∈A,∑j∈B,g i j a ∂μ:=by
  constructor
  · exact integrable_finset_sum _ (fun i hi=>integrable_finset_sum _ (hf i hi))
  · rw [integral_finset_sum _ (fun i hi=>(integrable_finset_sum _ (hf i hi)).integrableOn),
      integral_finset_sum _ (fun i hi=>(integrable_finset_sum _ (hg i hi)).integrableOn)]
    apply Finset.sum_congr rfl;intro i hi
    rw [integral_finset_sum _ (fun j hj=>(hf i hi j hj).integrableOn),integral_finset_sum _ (fun j hj=>(hg i hi j hj).integrableOn)]
    exact Finset.sum_congr rfl (he i hi)
#print axioms intervalIntegral_double_sum
#print axioms integral_double_sum_match
end
end ASEP1D
