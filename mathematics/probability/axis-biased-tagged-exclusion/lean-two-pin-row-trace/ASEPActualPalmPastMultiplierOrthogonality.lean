import ASEPActualPalmMarkedEnvironmentMartingaleL2
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmSimplePastMultiplierZero {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) (g:Ω→ℝ) (hg:Integrable g μ)
    (h0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,g a ∂μ=0)
    (f:@SimpleFunc Ω m₀ ℝ):
    (∫a,f a*g a ∂μ)=0:=by
  letI:MeasurableSpace Ω:=m₀
  have hI:∀f:SimpleFunc Ω ℝ,Integrable (fun a=>f a*g a) μ:=by
    intro f
    have H:∀a,‖f a‖≤∑x∈f.range,‖x‖:=fun a=>Finset.single_le_sum (f:=fun x:ℝ=>‖x‖) (fun _ _=>norm_nonneg _) (SimpleFunc.mem_range_self f a)
    apply (hg.norm.const_mul (∑x∈f.range,‖x‖)).mono'
    · exact ((f.measurable.mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    · exact Eventually.of_forall fun a=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (H a) (norm_nonneg _)
  induction f using SimpleFunc.induction with
  | @const c s hs =>
    have he:(fun a=>(SimpleFunc.piecewise s hs (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0)) a*g a)=
        s.indicator (fun a=>c*g a):=by
      funext a;rw [SimpleFunc.coe_piecewise];by_cases h:a∈s <;> simp [h]
    rw [he,integral_indicator (hm s hs),integral_const_mul,h0 s hs,mul_zero]
  | @add f h _ hf hh =>
    change (∫a,(f a+h a)*g a ∂μ)=0
    simp_rw [add_mul]
    rw [integral_add (hI f) (hI h),hf,hh,add_zero]

theorem actualPalmBoundedPastMultiplierZero {Ω:Type*} {m m₀:MeasurableSpace Ω}
    (hm:m₀≤m) (μ:@Measure Ω m) (g:Ω→ℝ) (hg:Integrable g μ)
    (h0:∀B:Set Ω,@MeasurableSet Ω m₀ B→∫a in B,g a ∂μ=0)
    (f:Ω→ℝ) (hf:@StronglyMeasurable Ω ℝ _ m₀ f) (C:ℝ) (hC:0≤C) (hB:∀ᵐa∂μ,|f a|≤C):
    (∫a,f a*g a ∂μ)=0:=by
  letI:MeasurableSpace Ω:=m₀
  let clamp:=fun x:ℝ=>max (-C) (min C x)
  have hclamp:Continuous clamp:=continuous_const.max (continuous_const.min continuous_id)
  let F:=fun n=> (hf.approx n).map clamp
  have hE:∀n:ℕ,(∫a,F n a*g a ∂μ)=0:=fun n=>actualPalmSimplePastMultiplierZero hm μ g hg h0 _
  have hlim:Tendsto (fun n:ℕ=>∫a,F n a*g a ∂μ) atTop (𝓝 (∫a,f a*g a ∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun a=>C*‖g a‖)
    · intro n
      exact (((F n).measurable.mono hm le_rfl).stronglyMeasurable.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    · exact hg.norm.const_mul _
    · intro n
      apply Eventually.of_forall
      intro a
      change ‖clamp ((hf.approx n) a)*g a‖≤_
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩) (norm_nonneg _)
    · filter_upwards [hB] with a ha
      have hc:clamp (f a)=f a:=by
        unfold clamp
        rw [min_eq_right (abs_le.mp ha).2,max_eq_right (abs_le.mp ha).1]
      have H: Tendsto (fun n=>F n a) atTop (𝓝 (f a)):=by
        change Tendsto (fun n=>clamp ((hf.approx n) a)) atTop (𝓝 (f a))
        rw [←hc]
        exact (hclamp.continuousAt.tendsto).comp (hf.tendsto_approx a)
      exact H.mul tendsto_const_nhds
  simp_rw [hE] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

#print axioms actualPalmSimplePastMultiplierZero
#print axioms actualPalmBoundedPastMultiplierZero
end
end ASEPTwoPin
