import ASEPActualPalmCloudUnitEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmCloudUnitPrimitiveBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2) (j:ℕ):
    ∀ᵐa ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,(j:NNReal)≤t→t≤(j:NNReal)+1→
      (actualPalmCloudEnvAdditive ρ hρ hρ1 f t a-actualPalmCloudEnvAdditive ρ hρ hρ1 f j a)^2≤
        actualPalmCloudUnitEnergy ρ hρ hρ1 f j a:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let X:=fun a:ActualPalmMarkedRealTimePath=>fun v:ℝ=>actualPalmCloudEnvObs ρ hρ hρ1 f a v.toNNReal
  have hSq:∀ᵐa ∂μ,IntegrableOn (fun v=>(X a v)^2) (Ioc (j:ℝ) ((j:ℝ)+1)) volume:=
    (actualPalmCloudEnvSquareProductIntegrable ρ hρ hρ1 p hp hpos f j).prod_right_ae
  filter_upwards [hSq,actualPalmCloudEnvIntegralAllAE ρ hρ hρ1 p hp hpos f] with a hS hI
  intro t hjt htj
  let ν:=volume.restrict (Ioc (j:ℝ) ((j:ℝ)+1))
  have hν:ν.real univ=1:=by unfold ν;rw [measureReal_restrict_apply_univ,Measure.real,Real.volume_Ioc,add_sub_cancel_left,ENNReal.ofReal_one,ENNReal.toReal_one]
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  have hJ:Integrable (fun v=>|X a v|) ν:=by
    have ht:(j:ℝ)≤(j:ℝ)+1:=by linarith
    have H:IntervalIntegrable (X a) volume (j:ℝ) ((j:ℝ)+1):=by
      have h:IntervalIntegrable (X a) volume 0 (((j:NNReal)+1):ℝ):=hI ((j:NNReal)+1)
      exact (hI j).symm.trans h
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp H.abs
  let B:=∫v,|X a v| ∂ν
  have hB:0≤B:=integral_nonneg fun _=>abs_nonneg _
  have hBS:B^2≤actualPalmCloudUnitEnergy ρ hρ hρ1 f j a:=by
    have hL:(∫v,2*B*|X a v| ∂ν)≤∫v,(X a v)^2+B^2 ∂ν:=by
      apply integral_mono (hJ.const_mul (2*B)) (hS.add (integrable_const _))
      intro v
      change 2*B*|X a v|≤(X a v)^2+B^2
      nlinarith [sq_nonneg (|X a v|-B),sq_abs (X a v)]
    rw [integral_const_mul,integral_add hS (integrable_const _),integral_const,hν,one_smul] at hL
    change 2*B*B≤actualPalmCloudUnitEnergy ρ hρ hρ1 f j a+B^2 at hL
    nlinarith
  have hAB:|actualPalmCloudEnvAdditive ρ hρ hρ1 f t a-actualPalmCloudEnvAdditive ρ hρ hρ1 f j a|≤B:=by
    have hjt':(j:ℝ)≤(t:ℝ):=by exact_mod_cast hjt
    have htj':(t:ℝ)≤(j:ℝ)+1:=by exact_mod_cast htj
    have hD:IntervalIntegrable (X a) volume (j:ℝ) (t:ℝ):=(hI j).symm.trans (hI t)
    have hA:=intervalIntegral.integral_add_adjacent_intervals (hI j) hD
    change (∫v in 0..(j:ℝ),X a v)+(∫v in (j:ℝ)..(t:ℝ),X a v)=∫v in 0..(t:ℝ),X a v at hA
    have he:actualPalmCloudEnvAdditive ρ hρ hρ1 f t a-actualPalmCloudEnvAdditive ρ hρ hρ1 f j a=∫v in (j:ℝ)..(t:ℝ),X a v:=by
      unfold actualPalmCloudEnvAdditive
      change (∫v in 0..(t:ℝ),X a v)-(∫v in 0..(j:ℝ),X a v)=_
      linarith
    rw [he]
    have H:=intervalIntegral.norm_integral_le_integral_norm (a:=(j:ℝ)) (b:=(t:ℝ)) (μ:=volume) (f:=X a) hjt'
    apply (show |∫v in (j:ℝ)..(t:ℝ),X a v|≤∫v in (j:ℝ)..(t:ℝ),|X a v| from by simpa only [Real.norm_eq_abs] using H).trans
    rw [intervalIntegral.integral_of_le hjt']
    exact setIntegral_mono_set hJ (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun v hv=>Ioc_subset_Ioc_right htj' hv)
  exact (by rw [←sq_abs];exact ((sq_le_sq₀ (abs_nonneg _) hB).mpr hAB).trans hBS)

#print axioms actualPalmCloudUnitPrimitiveBound
end
end ASEPTwoPin
