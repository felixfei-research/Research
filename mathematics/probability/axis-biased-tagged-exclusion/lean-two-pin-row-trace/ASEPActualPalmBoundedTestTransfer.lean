import ASEPActualPalmMarkedTaggedKVVectorCadlagFunctionalComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmBoundedTestTransfer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f g:NNReal→Ω→ℝ) (C:ℝ) (hC:0≤C)
    (hf:∀T,Measurable (f T)) (hg:∀T,Measurable (g T))
    (hb:∀T a,|f T a|≤C∧|g T a|≤C)
    (h:∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|ε < |f T a-g T a|}) atTop (𝓝 0)):
    Tendsto (fun T:NNReal=>(∫a,f T a ∂μ)-(∫a,g T a ∂μ)) atTop (𝓝 0):=by
  have hfI(T:NNReal):Integrable (f T) μ:=
    (integrable_const C).mono' (hf T).aestronglyMeasurable (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using (hb T a).1)
  have hgI(T:NNReal):Integrable (g T) μ:=
    (integrable_const C).mono' (hg T).aestronglyMeasurable (Eventually.of_forall fun a=>by simpa [Real.norm_eq_abs] using (hb T a).2)
  have H(T:NNReal)(ε:ℝ)(hε:0<ε):
      |(∫a,f T a ∂μ)-(∫a,g T a ∂μ)|≤ε+2*C*(μ {a|ε < |f T a-g T a|}).toReal:=by
    let A:={a|ε < |f T a-g T a|}
    have hA:MeasurableSet A:=measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hf T).sub (hg T)))
    rw [←integral_sub (hfI T) (hgI T)]
    apply abs_integral_le_integral_abs.trans
    have hI:Integrable (fun a=>ε+A.indicator (fun _=>2*C) a) μ:=
      (integrable_const ε).add ((integrable_const (2*C)).indicator hA)
    apply (integral_mono ((hfI T).sub (hgI T)).abs hI ?_).trans
    · rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),integral_const,integral_indicator hA,setIntegral_const]
      simp [measureReal_def,smul_eq_mul,mul_comm,A]
    · intro a
      change |f T a-g T a|≤ε+A.indicator (fun _=>2*C) a
      by_cases ha:a∈A
      · rw [Set.indicator_of_mem ha]
        have :=abs_sub_le (f T a) 0 (g T a)
        simp only [sub_zero,zero_sub,abs_neg] at this
        linarith [(hb T a).1,(hb T a).2]
      · rw [Set.indicator_of_notMem ha,add_zero]
        exact le_of_not_gt ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hL:= (ENNReal.tendsto_toReal (by simp : (0:ENNReal)≠⊤)).comp (h (ε/2) (by positivity))
  have hR:Tendsto (fun T:NNReal=>2*C*(μ {a|ε/2 < |f T a-g T a|}).toReal) atTop (𝓝 0):=by
    simpa using hL.const_mul (2*C)
  filter_upwards [hR.eventually (eventually_lt_nhds (show 0<ε/2 by positivity))] with T hT
  rw [Real.dist_eq,sub_zero]
  have :=H T (ε/2) (by positivity)
  linarith
#print axioms actualPalmBoundedTestTransfer
end
end ASEPTwoPin
