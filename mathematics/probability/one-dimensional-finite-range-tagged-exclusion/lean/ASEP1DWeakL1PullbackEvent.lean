import ASEP1DWeakGradientMean
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem measurePreserving_eventDensity {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ:Measure α) (ν:Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g:α→β) (hg:MeasurePreserving g μ ν) (A:Set α):
    ∃k:β→ℝ,Measurable k∧(∀b,0≤k b∧k b≤1)∧
      ∀f:β→ℝ,Measurable f→(∫a in A,f (g a)∂μ)=∫b,k b*f b∂ν:=by
  let ω:=Measure.map g (μ.restrict A)
  have hω:ω≤ν:=by
    unfold ω
    rw [←hg.map_eq]
    exact Measure.map_mono Measure.restrict_le_self hg.measurable
  haveI:IsFiniteMeasure ω:=isFiniteMeasure_of_le _ hω
  let r:=ω.rnDeriv ν
  let k:=fun b=>min (r b).toNNReal 1
  have hk:Measurable k:=((ENNReal.measurable_toNNReal.comp (ω.measurable_rnDeriv ν))).min measurable_const
  have hkr:∀ᵐb∂ν,(k b:ENNReal)=r b:=by
    have H:=ω.rnDeriv_le_one_of_le hω
    filter_upwards [H] with b hb
    change (↑(min (r b).toNNReal 1):ENNReal)=r b
    have ht:r b≠⊤:=ne_of_lt (hb.trans_lt (by simp))
    have hR:(r b).toNNReal≤1:=by exact_mod_cast (show ((r b).toNNReal:ENNReal)≤1 from by rw [ENNReal.coe_toNNReal ht];exact hb)
    rw [min_eq_left hR,ENNReal.coe_toNNReal ht]
  have hEq:ν.withDensity (fun b=>(k b:ENNReal))=ω:=by
    rw [withDensity_congr_ae hkr]
    exact ω.withDensity_rnDeriv_eq ν (Measure.absolutelyContinuous_of_le hω)
  refine ⟨fun b=>(k b:ℝ),(show Measurable (fun x:NNReal=>(x:ℝ)) from continuous_subtype_val.measurable).comp hk,fun b=>⟨NNReal.coe_nonneg _,by exact_mod_cast min_le_right ((r b).toNNReal) 1⟩,?_⟩
  intro f hf
  rw [←integral_map hg.measurable.aemeasurable hf.stronglyMeasurable.aestronglyMeasurable]
  change (∫b,f b∂ω)=_
  rw [←hEq,integral_withDensity_eq_integral_smul hk]
  rfl
theorem weakL1_pullback_eventLimit {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ:Measure α) (ν:Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g:α→β) (hg:MeasurePreserving g μ ν) (A:Set α) (U:ℕ→β→ℝ) (u:β→ℝ)
    (hU:∀n,Measurable (U n)) (hu:Measurable u)
    (h:∀f:β→ℝ,Measurable f→∀C:ℝ,(∀b,|f b|≤C)→Tendsto (fun n=>∫b,f b*U n b∂ν) atTop (𝓝 (∫b,f b*u b∂ν))):
    Tendsto (fun n=>∫a in A,U n (g a)∂μ) atTop (𝓝 (∫a in A,u (g a)∂μ)):=by
  obtain ⟨k,hk,hB,hE⟩:=measurePreserving_eventDensity μ ν g hg A
  have E:=h k hk 1 (fun b=>by rw [abs_of_nonneg (hB b).1];exact (hB b).2)
  simp_rw [hE _ (hU _),hE _ hu]
  exact E
#print axioms measurePreserving_eventDensity
#print axioms weakL1_pullback_eventLimit
end
end ASEP1D
