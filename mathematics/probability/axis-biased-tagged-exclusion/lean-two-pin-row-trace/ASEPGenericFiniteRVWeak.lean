import ASEPGenericFiniteWeakMoment
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000
theorem asepGenericFiniteRVWeak {Ω I α:Type*} [MeasurableSpace Ω] [Fintype I] (l:Filter α) (μ:Measure Ω) [IsProbabilityMeasure μ] (ν:Measure (I→ℝ)) [IsProbabilityMeasure ν]
    (X:α→Ω→I→ℝ) (hX:∀n i,MemLp (fun z=>X n z i) 2 μ)
    (h:∀k:I→ℝ,Tendsto (fun n=>∫z,asepCharacteristicPhase (∑i:I,k i*X n z i) ∂μ) l (𝓝 (∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂ν)))
    (C:ℝ) (hC:0≤C) (hm:∀ᶠn in l,(∑i:I,∫z,(X n z i)^2 ∂μ)≤C)
    (f:C(I→ℝ,ℂ)) (B:ℝ) (hB:0≤B) (hf:∀x,‖f x‖≤B):
    Tendsto (fun n=>∫z,f (X n z) ∂μ) l (𝓝 (∫x,f x ∂ν)):=by
  let μ':=fun n=>Measure.map (X n) μ
  have hXM(n:α):AEMeasurable (X n) μ:=aemeasurable_pi_lambda _ fun i=>(hX n i).aestronglyMeasurable.aemeasurable
  haveI(n:α):IsProbabilityMeasure (μ' n):=Measure.isProbabilityMeasure_map (hXM n)
  have hI(n:α)(g:C(I→ℝ,ℂ)):(∫x,g x ∂μ' n)=(∫z,g (X n z) ∂μ):=integral_map (hXM n) g.continuous.measurable.aestronglyMeasurable
  have h'(k:I→ℝ):Tendsto (fun n=>∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂μ' n) l (𝓝 (∫x,asepCharacteristicPhase (∑i:I,k i*x i) ∂ν)):=by
    let g:C(I→ℝ,ℂ):=⟨fun x=>asepCharacteristicPhase (∑i:I,k i*x i),by unfold asepCharacteristicPhase;fun_prop⟩
    change Tendsto (fun n=>∫x,g x ∂μ' n) l _
    simp_rw [hI]
    exact h k
  have hP(i:I):Continuous (fun x:I→ℝ=>(x i)^2):=(continuous_apply i).pow 2
  have hS(n:α)(i:I):Integrable (fun x:I→ℝ=>(x i)^2) (μ' n):=
    (integrable_map_measure (hP i).measurable.aestronglyMeasurable (hXM n)).2 ((memLp_two_iff_integrable_sq (hX n i).aestronglyMeasurable).mp (hX n i))
  have hE(n:α)(i:I):(∫x,(x i)^2 ∂μ' n)=(∫z,(X n z i)^2 ∂μ):=integral_map (hXM n) (hP i).measurable.aestronglyMeasurable
  have H:=asepGenericFiniteWeakMoment l μ' ν h' hS C hC (by simpa only [hE] using hm) f B hB hf
  simpa only [hI] using H
#print axioms asepGenericFiniteRVWeak
end
end ASEPTwoPin
