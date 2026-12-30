import ASEP1DCountableProductL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def countableProductL2 {ι α:Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace α]
    (μ:Measure α) [SFinite μ] (X:lp (fun _:ι=>Lp ℝ 2 μ) 2):Lp ℝ 2 ((Measure.count:Measure ι).prod μ):=
  (countableProductL2_memLp μ X).toLp _
theorem countableProductL2_ae {ι α:Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace α]
    (μ:Measure α) [SFinite μ] (X:lp (fun _:ι=>Lp ℝ 2 μ) 2):
    ∀ᵐq∂((Measure.count:Measure ι).prod μ),countableProductL2 μ X q=X q.1 q.2:=MemLp.coeFn_toLp _
theorem countableProductL2_norm {ι α:Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace α]
    (μ:Measure α) [SFinite μ] (X:lp (fun _:ι=>Lp ℝ 2 μ) 2):‖countableProductL2 μ X‖=‖X‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
  rw [←Lp2_lintegral_square]
  have hE: (∫⁻q,‖countableProductL2 μ X q‖ₑ^2∂((Measure.count:Measure ι).prod μ))=∫⁻q:ι×α,‖X q.1 q.2‖ₑ^2∂(Measure.count:Measure ι).prod μ:=by
    apply lintegral_congr_ae
    filter_upwards [countableProductL2_ae μ X] with q hq
    rw [hq]
  rw [hE]
  have hM:Measurable (fun q:ι×α=>X q.1 q.2):=measurable_countable_uncurry _ (fun i=>(Lp.stronglyMeasurable (X i)).measurable)
  rw [lintegral_prod _ (hM.enorm.pow_const (2:ℕ)).aemeasurable,lintegral_count]
  simp_rw [Lp2_lintegral_square]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun i=>sq_nonneg ‖X i‖)]
  · rw [show ‖X‖^2=∑'i,‖X i‖^2 by simpa using lp.norm_rpow_eq_tsum (by norm_num:0<(2:ENNReal).toReal) X]
  · simpa using (lp.memℓp X).summable (by norm_num:0<(2:ENNReal).toReal)
def countableProductL2Isometry {ι α:Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] [MeasurableSpace α]
    (μ:Measure α) [SFinite μ]:lp (fun _:ι=>Lp ℝ 2 μ) 2→ₗᵢ[ℝ]Lp ℝ 2 ((Measure.count:Measure ι).prod μ) where
  toFun:=countableProductL2 μ
  map_add' X Y:=by
    have hXY:∀ᵐη∂μ,∀i:ι,(X i+Y i) η=X i η+Y i η:=ae_all_iff.mpr fun i=>Lp.coeFn_add (X i) (Y i)
    have hP:∀ᵐq∂((Measure.count:Measure ι).prod μ),∀i:ι,(X i+Y i) q.2=X i q.2+Y i q.2:=Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hXY
    apply Lp.ext
    filter_upwards [countableProductL2_ae μ (X+Y),countableProductL2_ae μ X,countableProductL2_ae μ Y,Lp.coeFn_add (countableProductL2 μ X) (countableProductL2 μ Y),hP] with q h1 h2 h3 h4 h5
    rw [h1,h4,Pi.add_apply,h2,h3]
    rw [lp.coeFn_add,Pi.add_apply]
    exact h5 q.1
  map_smul' c X:=by
    have hXY:∀ᵐη∂μ,∀i:ι,(c•X i) η=c*X i η:=ae_all_iff.mpr fun i=>Lp.coeFn_smul c (X i)
    have hP:∀ᵐq∂((Measure.count:Measure ι).prod μ),∀i:ι,(c•X i) q.2=c*X i q.2:=Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hXY
    apply Lp.ext
    filter_upwards [countableProductL2_ae μ (c•X),countableProductL2_ae μ X,Lp.coeFn_smul c (countableProductL2 μ X),hP] with q h1 h2 h3 h4
    change countableProductL2 μ (c•X) q=(c•countableProductL2 μ X) q
    rw [h1,h3,Pi.smul_apply,h2,lp.coeFn_smul,Pi.smul_apply]
    exact h4 q.1
  norm_map':=countableProductL2_norm μ
#print axioms countableProductL2_ae
#print axioms countableProductL2_norm
#print axioms countableProductL2Isometry
end
end ASEP1D
