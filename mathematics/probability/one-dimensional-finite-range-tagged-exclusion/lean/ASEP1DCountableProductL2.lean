import ASEP1DArrowProductMeasure
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem measurable_countable_uncurry {ι α β:Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace α] [MeasurableSpace β]
    (f:ι→α→β) (hf:∀i,Measurable (f i)):Measurable (Function.uncurry f):=by
  intro s hs
  have E:(Function.uncurry f) ⁻¹' s=⋃i:ι,({i}:Set ι) ×ˢ ((f i) ⁻¹' s):=by ext x;simp;tauto
  rw [E]
  exact MeasurableSet.iUnion fun i=>(measurableSet_singleton i).prod (hf i hs)
theorem Lp2_lintegral_square {α:Type*} [MeasurableSpace α] (μ:Measure α) (f:Lp ℝ 2 μ):
    (∫⁻x,‖f x‖ₑ^2∂μ)=ENNReal.ofReal (‖f‖^2):=by
  have H:=Lp.enorm_def f
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num:(2:ENNReal)≠0) (by norm_num:(2:ENNReal)≠⊤)] at H
  norm_num at H
  rw [Lp.norm_def,ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_lt_top.ne,H,←ENNReal.rpow_natCast _ 2,←ENNReal.rpow_mul]
  norm_num
theorem countableProductL2_memLp {ι α:Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace α]
    (μ:Measure α) [SFinite μ] (X:lp (fun _:ι=>Lp ℝ 2 μ) 2):
    MemLp (fun q:ι×α=>X q.1 q.2) 2 (Measure.count.prod μ):=by
  have hM:Measurable (fun q:ι×α=>X q.1 q.2):=measurable_countable_uncurry _ (fun i=>(Lp.stronglyMeasurable (X i)).measurable)
  refine ⟨hM.stronglyMeasurable.aestronglyMeasurable,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num:(2:ENNReal)≠0) (by norm_num:(2:ENNReal)≠⊤)]
  norm_num
  have E:(∫⁻q:ι×α,‖X q.1 q.2‖ₑ^2∂Measure.count.prod μ)=ENNReal.ofReal (‖X‖^2):=by
    rw [lintegral_prod _ (hM.enorm.pow_const (2:ℕ)).aemeasurable,lintegral_count]
    simp_rw [Lp2_lintegral_square]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun i=>sq_nonneg ‖X i‖)]
    · rw [show ‖X‖^2=∑'i,‖X i‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ENNReal).toReal) X]
    · simpa using (lp.memℓp X).summable (by norm_num:0<(2:ENNReal).toReal)
  rw [E]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
#print axioms measurable_countable_uncurry
#print axioms Lp2_lintegral_square
#print axioms countableProductL2_memLp
end
end ASEP1D
