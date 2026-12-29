import ASEPActualPalmCloudEnvAdditiveLinear
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCloudEnvAdditiveAbsIntegralMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (T:NNReal):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let A:=fun a=>∫v in 0..(T:ℝ),|actualPalmCloudEnvObs ρ hρ hρ1 f a v.toNNReal|
    Integrable A μ∧(∫a,A a ∂μ)≤(T:ℝ)*‖f‖:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let X:=fun a:ActualPalmMarkedRealTimePath=>fun v:ℝ=>|actualPalmCloudEnvObs ρ hρ hρ1 f a v.toNNReal|
  have hX:Integrable (Function.uncurry X) (μ.prod (volume.restrict (Ioc 0 (T:ℝ)))):=
    (actualPalmCloudEnvObsTimeProductIntegrable ρ hρ hρ1 p hp hpos f T).norm
  let A:=fun a=>∫v in 0..(T:ℝ),X a v
  have he:A=(fun a=>∫v in Ioc 0 (T:ℝ),X a v):=by funext a;exact intervalIntegral.integral_of_le T.2
  have hAI:Integrable A μ:=by rw [he];exact hX.integral_prod_left
  refine ⟨hAI,?_⟩
  change (∫a,A a ∂μ)≤_
  rw [he,integral_integral_swap hX]
  have hB:∀v:ℝ,(∫a,X a v ∂μ)≤‖f‖:=fun v=>actualPalmCloudEnvObsAbsoluteMean ρ hρ hρ1 p hp hpos f v.toNNReal
  have hI:Integrable (fun v=>∫a,X a v ∂μ) (volume.restrict (Ioc 0 (T:ℝ))):=hX.integral_prod_right
  apply (integral_mono hI (integrable_const _) hB).trans_eq
  rw [integral_const,measureReal_restrict_apply_univ,Measure.real,Real.volume_Ioc,sub_zero]
  rw [ENNReal.toReal_ofReal (NNReal.coe_nonneg T),smul_eq_mul]

theorem actualPalmCloudEnvAdditiveCrudeMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (T:NNReal) (ε:ℝ) (hε:0<ε):
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1 f t a| }≤
      ENNReal.ofReal ((T:ℝ)*‖f‖/ε):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let X:=fun a:ActualPalmMarkedRealTimePath=>fun v:ℝ=>actualPalmCloudEnvObs ρ hρ hρ1 f a v.toNNReal
  let A:=fun a=>∫v in 0..(T:ℝ),|X a v|
  have hA:∀a,0≤A a:=fun a=>intervalIntegral.integral_nonneg T.2 fun _ _=>abs_nonneg _
  obtain ⟨hAI,hmean⟩:=actualPalmCloudEnvAdditiveAbsIntegralMean ρ hρ hρ1 p hp hpos f T
  change Integrable A μ at hAI
  change (∫a,A a ∂μ)≤_ at hmean
  have hpath:∀ᵐa ∂μ,∀t:NNReal,t≤T→|actualPalmCloudEnvAdditive ρ hρ hρ1 f t a|≤A a:=by
    filter_upwards [actualPalmCloudEnvIntegralAllAE ρ hρ hρ1 p hp hpos f] with a ha
    intro t ht
    have H:=intervalIntegral.norm_integral_le_integral_norm (a:=0) (b:=(t:ℝ)) (μ:=volume) (f:=X a) t.2
    apply (show |actualPalmCloudEnvAdditive ρ hρ hρ1 f t a|≤∫v in 0..(t:ℝ),|X a v| from by
      simpa only [actualPalmCloudEnvAdditive,X,Real.norm_eq_abs] using H).trans
    have hle:(t:ℝ)≤(T:ℝ):=by exact_mod_cast ht
    have hI:IntervalIntegrable (fun v=>|X a v|) volume t T:=(ha t).symm.trans (ha T) |>.abs
    have H2:=intervalIntegral.integral_add_adjacent_intervals (ha t).abs hI
    change (∫v in 0..(t:ℝ),|X a v|)+(∫v in (t:ℝ)..(T:ℝ),|X a v|)=A a at H2
    have hpos':0≤∫v in (t:ℝ)..(T:ℝ),|X a v|:=intervalIntegral.integral_nonneg hle fun _ _=>abs_nonneg _
    linarith
  have hM:=mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hA) hAI ε
  have hL:μ.real {a|ε≤A a}≤(T:ℝ)*‖f‖/ε:=by
    apply (le_div_iff₀ hε).mpr;linarith
  apply le_trans (b:=μ {a|ε≤A a})
  · apply measure_mono_ae
    filter_upwards [hpath] with a ha
    intro h
    obtain ⟨t,ht,h⟩:=h
    exact (h.trans_le (ha t ht)).le
  · rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hL

#print axioms actualPalmCloudEnvAdditiveAbsIntegralMean
#print axioms actualPalmCloudEnvAdditiveCrudeMaximal
end
end ASEPTwoPin
