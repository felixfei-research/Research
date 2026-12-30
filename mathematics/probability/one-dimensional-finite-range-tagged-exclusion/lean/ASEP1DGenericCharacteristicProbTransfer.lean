import ASEP1DActualPhysicalProxyLimit
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem characteristicProbTransfer_bound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Y:Ω→ℝ) (hX:AEStronglyMeasurable X μ) (hY:AEStronglyMeasurable Y μ) (ε:ℝ) (he:0≤ε):
    ‖(∫ω,asepCharacteristicPhase (X ω)∂μ)-(∫ω,asepCharacteristicPhase (Y ω)∂μ)‖≤
      ε+2*(μ {ω|ε< |X ω-Y ω|}).toReal:=by
  let d:=fun ω=>|X ω-Y ω|
  have hd:AEMeasurable d μ:=by simpa [d,Real.norm_eq_abs] using (hX.sub hY).norm.aemeasurable
  let U:={ω|ε<hd.mk d ω}
  have hU:MeasurableSet U:=measurableSet_lt measurable_const hd.measurable_mk
  have hUeq:μ U=μ {ω|ε<d ω}:=by
    apply measure_congr
    filter_upwards [hd.ae_eq_mk] with ω h
    apply propext
    change ε<hd.mk d ω ↔ ε<d ω
    rw [←h]
  let f:=fun ω=>asepCharacteristicPhase (X ω)
  let g:=fun ω=>asepCharacteristicPhase (Y ω)
  have hf:Integrable f μ:=Integrable.of_bound (asepCharacteristicPhaseContinuous.comp_aestronglyMeasurable hX) 1 (Eventually.of_forall fun ω=>(asepCharacteristicPhaseNorm _).le)
  have hg:Integrable g μ:=Integrable.of_bound (asepCharacteristicPhaseContinuous.comp_aestronglyMeasurable hY) 1 (Eventually.of_forall fun ω=>(asepCharacteristicPhaseNorm _).le)
  have hI:Integrable (U.indicator (fun _=>(2:ℝ))) μ:=(integrable_const _).indicator hU
  change ‖(∫ω,f ω∂μ)-(∫ω,g ω∂μ)‖≤_
  rw [←integral_sub hf hg]
  apply (norm_integral_le_integral_norm _).trans
  have H:∀ᵐω∂μ,‖f ω-g ω‖≤ε+U.indicator (fun _=>(2:ℝ)) ω:=by
    filter_upwards [hd.ae_eq_mk] with ω h
    by_cases hh:ω∈U
    · rw [Set.indicator_of_mem hh]
      have J:=norm_sub_le (f ω) (g ω)
      unfold f g at J
      rw [asepCharacteristicPhaseNorm,asepCharacteristicPhaseNorm] at J
      linarith
    · rw [Set.indicator_of_notMem hh,add_zero]
      have J:=asepCharacteristicPhaseLipschitz (X ω) (Y ω)
      have hD:|X ω-Y ω|≤ε:=by
        change ¬ε<hd.mk d ω at hh
        rw [←h] at hh
        exact le_of_not_gt hh
      exact J.trans hD
  have J:=integral_mono_ae (hf.sub hg).norm ((integrable_const ε).add hI) H
  simp only [Pi.add_apply,Pi.sub_apply] at J
  rw [integral_add (integrable_const ε) hI,integral_const,integral_indicator hU,integral_const] at J
  simpa [Measure.real,Measure.restrict_apply MeasurableSet.univ,hUeq,smul_eq_mul,mul_comm] using J
theorem characteristicProbTransfer_limit {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (l:Filter ι)
    (X Y:ι→Ω→ℝ) (hX:∀n,AEStronglyMeasurable (X n) μ) (hY:∀n,AEStronglyMeasurable (Y n) μ)
    (hP:∀ε:ℝ,0<ε→Tendsto (fun n=>μ {ω|ε< |X n ω-Y n ω|}) l (𝓝 0)):
    Tendsto (fun n=>‖(∫ω,asepCharacteristicPhase (X n ω)∂μ)-(∫ω,asepCharacteristicPhase (Y n ω)∂μ)‖) l (𝓝 0):=by
  apply tendsto_order.2
  refine ⟨fun a ha=>Eventually.of_forall fun n=>ha.trans_le (norm_nonneg _),?_⟩
  intro ε he
  have H:=hP (ε/2) (by positivity)
  have H' := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp H
  have H2:Tendsto (fun n=>2*(μ {ω|ε/2< |X n ω-Y n ω|}).toReal) l (𝓝 0):=by simpa using H'.const_mul 2
  filter_upwards [(tendsto_order.1 H2).2 (ε/2) (by positivity)] with n hn
  have J:=characteristicProbTransfer_bound μ (X n) (Y n) (hX n) (hY n) (ε/2) (by positivity)
  linarith
#print axioms characteristicProbTransfer_bound
#print axioms characteristicProbTransfer_limit
end
end ASEP1D
