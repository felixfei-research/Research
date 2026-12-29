import ASEPActualPalmMarkedTaggedKVVectorFunctionalComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPalmMarkedRawMartingaleRightContinuousAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>actualPalmMarkedAxisRawMartingale p k v.toNNReal a) (𝓝[≥] t)
        (𝓝 (actualPalmMarkedAxisRawMartingale p k t.toNNReal a)):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  have hRate:∀ᵐa∂μ,∀i:Fin 4,∀t:NNReal,actualPalmMarkedAdaptedCumulativeRate p i t a=actualPalmMarkedIntegratedRate p i 0 t a:=by
    rw [ae_all_iff];exact fun i=>actualPalmMarkedAdaptedCumulativeRateExactAllAE ρ hρ hρ1 p hp hpos i
  filter_upwards [hRate] with a ha
  intro t ht
  obtain ⟨u,hu,h⟩:=actualPalmMarkedCountRegularizationRightConstant a t.toNNReal
  have hu':t<(u:ℝ):=by
    have H:(t.toNNReal:ℝ)<(u:ℝ):=by exact_mod_cast hu
    rwa [Real.coe_toNNReal _ ht] at H
  have hC:∀ᶠv:ℝ in 𝓝[≥] t,actualPalmMarkedCountRegularization a v.toNNReal=actualPalmMarkedCountRegularization a t.toNNReal:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu')] with v hv hv'
    have hv0:0≤v:=ht.trans hv
    have hvu:v.toNNReal<u:=by
      apply NNReal.coe_lt_coe.mp
      rwa [Real.coe_toNNReal _ hv0]
    exact h v.toNNReal (Real.toNNReal_mono hv) hvu
  let w:=actualPalmMarkedAxisJumpWeight k
  have hT (i:Fin 4):Tendsto (fun v:ℝ=>w i*((actualPalmMarkedCountRegularization a v.toNNReal i:ℝ)-actualPalmMarkedIntegratedRate p i 0 v.toNNReal a)) (𝓝[≥] t)
      (𝓝 (w i*((actualPalmMarkedCountRegularization a t.toNNReal i:ℝ)-actualPalmMarkedIntegratedRate p i 0 t.toNNReal a))):=by
    have H:Tendsto (fun v:ℝ=>actualPalmMarkedIntegratedRate p i 0 v.toNNReal a) (𝓝[≥] t) (𝓝 (actualPalmMarkedIntegratedRate p i 0 t.toNNReal a)):=
      ((actualPalmMarkedCumulativeRateLipschitz p hp i a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply ((tendsto_const_nhds.sub H).const_mul (w i)).congr'
    filter_upwards [hC] with v hv
    rw [hv]
  have H:=tendsto_finset_sum (Finset.univ:Finset (Fin 4)) (fun i _=>hT i)
  unfold actualPalmMarkedAxisRawMartingale actualPalmMarkedCompensatedCount
  simp_rw [ha]
  exact H
#print axioms actualPalmMarkedRawMartingaleRightContinuousAE
end
end ASEPTwoPin
