import ASEP1DRankCorrectedCharacteristicRow
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem boundedProbability_L1 {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (l:Filter ι) (X:ι→Ω→ℝ) (hX:∀i,Measurable (X i)) (C:ℝ) (hC:0≤C)
    (hB:∀ᶠi in l,∀ᵐa∂μ,|X i a|≤C)
    (hP:∀ε:ℝ,0<ε→Tendsto (fun i=>μ {a|ε< |X i a|}) l (𝓝 0)):
    Tendsto (fun i=>∫a,|X i a|∂μ) l (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro x hx;exact Eventually.of_forall fun i=>hx.trans_le (integral_nonneg fun _=>abs_nonneg _)
  · intro ε hε
    let E:=fun i=>{a|ε/2< |X i a|}
    have hAbs(i:ι):Measurable (fun a=>|X i a|):=by simp_rw [←Real.norm_eq_abs];exact (hX i).norm
    have hE:∀i,MeasurableSet (E i):=fun i=>measurableSet_lt measurable_const (hAbs i)
    have ht:Tendsto (fun i=>C*(μ (E i)).toReal) l (𝓝 0):=by
      simpa using ((ENNReal.tendsto_toReal (a:=0) (by norm_num)).comp (hP (ε/2) (by positivity))).const_mul C
    filter_upwards [hB,(tendsto_order.1 ht).2 (ε/2) (by positivity)] with i hb hi
    have hXi:Integrable (fun a=>|X i a|) μ:=Integrable.of_bound (hAbs i).aestronglyMeasurable C (hb.mono fun a ha=>by rwa [Real.norm_eq_abs,abs_abs])
    have hInd:Integrable ((E i).indicator (fun _:Ω=>C)) μ:=(integrable_const C).indicator (hE i)
    have hDom:∀ᵐa∂μ,|X i a|≤ε/2+(E i).indicator (fun _:Ω=>C) a:=by
      filter_upwards [hb] with a ha
      by_cases H:a∈E i
      · rw [Set.indicator_of_mem H];linarith
      · rw [Set.indicator_of_notMem H]
        have HE:¬ε/2< |X i a|:=H
        linarith
    have H:=integral_mono_ae hXi ((integrable_const (ε/2)).add hInd) hDom
    change (∫a,|X i a|∂μ)≤∫a,(ε/2:ℝ)+(E i).indicator (fun _:Ω=>C) a∂μ at H
    rw [integral_add (integrable_const _) hInd,integral_indicator (hE i),integral_const,integral_const,measureReal_univ_eq_one,one_smul,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at H
    rw [mul_comm ((μ (E i)).toReal) C] at H
    linarith
#print axioms boundedProbability_L1
end
end ASEP1D
