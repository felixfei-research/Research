import ASEP1DRankCorrectionZeroEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem finiteSum_square_le {ι:Type*} (S:Finset ι) (f:ι→ℝ):
    (∑i∈S,f i)^2≤(S.card:ℝ)*∑i∈S,(f i)^2:=by
  have H:=Finset.sum_mul_sq_le_sq_mul_sq S (fun _=> (1:ℝ)) f
  simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] using H
theorem finiteSum_integral_square_le {α ι:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ]
    (S:Finset ι) (f:ι→α→ℝ) (hF:∀i∈S,Measurable (f i)) (C:ι→ℝ) (hC:∀i∈S,∀x,|f i x|≤C i):
    (∫x,(∑i∈S,f i x)^2 ∂μ)≤(S.card:ℝ)*∑i∈S,∫x,(f i x)^2 ∂μ:=by
  have hJ(i:ι)(hi:i∈S):Integrable (fun x=>(f i x)^2) μ:=by
    apply Integrable.of_bound ((hF i hi).pow_const 2).stronglyMeasurable.aestronglyMeasurable ((C i)^2)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hC i hi x) 2
  have hI:Integrable (fun x=>(∑i∈S,f i x)^2) μ:=by
    apply Integrable.of_bound ((Finset.measurable_sum _ hF).pow_const 2).stronglyMeasurable.aestronglyMeasurable ((∑i∈S,C i)^2)
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have H:= (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi=>hC i hi x)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  rw [←integral_finset_sum _ hJ,←integral_const_mul]
  exact integral_mono hI ((integrable_finset_sum _ hJ).const_mul _) (fun x=>finiteSum_square_le S (fun i=>f i x))
#print axioms finiteSum_square_le
#print axioms finiteSum_integral_square_le
end
end ASEP1D
