import ASEPFiniteRangeMarkedTaggedKVVectorFunctionalComparison
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeMarkedRawMartingaleRightContinuousAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>asepFiniteRangeMarkedAxisRawMartingale D p k v.toNNReal a) (𝓝[≥] t)
        (𝓝 (asepFiniteRangeMarkedAxisRawMartingale D p k t.toNNReal a)):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have hRate:∀ᵐa∂μ,∀i:{z:Site // z∈D},∀t:NNReal,asepFiniteRangeMarkedAdaptedCumulativeRate D p i t a=asepFiniteRangeMarkedIntegratedRate D p i 0 t a:=by
    rw [ae_all_iff];exact fun i=>asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE D ρ hρ hρ1 p hp i
  filter_upwards [hRate] with a ha
  intro t ht
  obtain ⟨u,hu,h⟩:=asepFiniteRangeMarkedCountRegularizationRightConstant D a t.toNNReal
  have hu':t<(u:ℝ):=by
    have H:(t.toNNReal:ℝ)<(u:ℝ):=by exact_mod_cast hu
    rwa [Real.coe_toNNReal _ ht] at H
  have hC:∀ᶠv:ℝ in 𝓝[≥] t,asepFiniteRangeMarkedCountRegularization D a v.toNNReal=asepFiniteRangeMarkedCountRegularization D a t.toNNReal:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu')] with v hv hv'
    have hv0:0≤v:=ht.trans hv
    have hvu:v.toNNReal<u:=by
      apply NNReal.coe_lt_coe.mp
      rwa [Real.coe_toNNReal _ hv0]
    exact h v.toNNReal (Real.toNNReal_mono hv) hvu
  let w:=asepFiniteRangeMarkedAxisJumpWeight D k
  have hT (i:{z:Site // z∈D}):Tendsto (fun v:ℝ=>w i*((asepFiniteRangeMarkedCountRegularization D a v.toNNReal i:ℝ)-asepFiniteRangeMarkedIntegratedRate D p i 0 v.toNNReal a)) (𝓝[≥] t)
      (𝓝 (w i*((asepFiniteRangeMarkedCountRegularization D a t.toNNReal i:ℝ)-asepFiniteRangeMarkedIntegratedRate D p i 0 t.toNNReal a))):=by
    have H:Tendsto (fun v:ℝ=>asepFiniteRangeMarkedIntegratedRate D p i 0 v.toNNReal a) (𝓝[≥] t) (𝓝 (asepFiniteRangeMarkedIntegratedRate D p i 0 t.toNNReal a)):=
      ((asepFiniteRangeMarkedCumulativeRateLipschitz D p hp i a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply ((tendsto_const_nhds.sub H).const_mul (w i)).congr'
    filter_upwards [hC] with v hv
    rw [hv]
  have H:=tendsto_finset_sum (Finset.univ:Finset {z:Site // z∈D}) (fun i _=>hT i)
  unfold asepFiniteRangeMarkedAxisRawMartingale asepFiniteRangeMarkedCompensatedCount
  simp_rw [ha]
  exact H
#print axioms asepFiniteRangeMarkedRawMartingaleRightContinuousAE
end
end ASEPTwoPin
