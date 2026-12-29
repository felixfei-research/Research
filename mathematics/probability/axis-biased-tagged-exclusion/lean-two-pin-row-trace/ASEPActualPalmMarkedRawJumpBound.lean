import ASEPActualPalmMarkedCompletedEnvMaximalDistance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmMarkedRawJumpLeftBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0<t→∃L:ℝ,
      Tendsto (fun v:ℝ=>actualPalmMarkedAxisRawMartingale p k v.toNNReal a) (𝓝[<] t) (𝓝 L)∧
      |actualPalmMarkedAxisRawMartingale p k t.toNNReal a-L|≤∑i:Fin 4,|actualPalmMarkedAxisJumpWeight k i|:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let w:=actualPalmMarkedAxisJumpWeight k
  have hRate:∀ᵐa∂μ,∀i:Fin 4,∀t:NNReal,actualPalmMarkedAdaptedCumulativeRate p i t a=actualPalmMarkedIntegratedRate p i 0 t a:=by
    rw [ae_all_iff];exact fun i=>actualPalmMarkedAdaptedCumulativeRateExactAllAE ρ hρ hρ1 p hp hpos i
  filter_upwards [actualPalmMarkedCountJumpExactlyOneAE ρ hρ hρ1 p hp,hRate] with a ha hRate
  intro t ht
  obtain ⟨c,b,hb,hc,hJ⟩:=ha t.toNNReal (Real.toNNReal_pos.mpr ht)
  have hb':(b:ℝ)<t:=by
    have H: (b:ℝ)<(t.toNNReal:ℝ):=by exact_mod_cast hb
    rwa [Real.coe_toNNReal _ ht.le] at H
  have hC:∀ᶠv:ℝ in 𝓝[<] t,actualPalmMarkedCountRegularization a v.toNNReal=c:=by
    filter_upwards [(eventually_gt_nhds hb').filter_mono (nhdsWithin_le_nhds (s:=Iio t)),self_mem_nhdsWithin] with v hv hvt
    have hv':0≤v:=b.2.trans hv.le
    exact hc v.toNNReal (by rw [←NNReal.coe_lt_coe,Real.coe_toNNReal _ hv'];exact hv) ((Real.toNNReal_lt_toNNReal_iff ht).mpr hvt)
  let L:=∑i:Fin 4,w i*((c i:ℝ)-actualPalmMarkedIntegratedRate p i 0 t.toNNReal a)
  have hT (i:Fin 4):Tendsto (fun v:ℝ=>w i*((actualPalmMarkedCountRegularization a v.toNNReal i:ℝ)-actualPalmMarkedIntegratedRate p i 0 v.toNNReal a)) (𝓝[<] t)
      (𝓝 (w i*((c i:ℝ)-actualPalmMarkedIntegratedRate p i 0 t.toNNReal a))):=by
    have H:Tendsto (fun v:ℝ=>actualPalmMarkedIntegratedRate p i 0 v.toNNReal a) (𝓝[<] t) (𝓝 (actualPalmMarkedIntegratedRate p i 0 t.toNNReal a)):=
      ((actualPalmMarkedCumulativeRateLipschitz p hp i a).continuous.comp continuous_real_toNNReal).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have H2:=(tendsto_const_nhds (x:=(c i:ℝ))).sub H
    apply (H2.const_mul (w i)).congr'
    filter_upwards [hC] with v hv
    rw [hv]
  refine ⟨L,?_,?_⟩
  · have H:=tendsto_finset_sum (Finset.univ:Finset (Fin 4)) (fun i _=>hT i)
    apply H.congr'
    filter_upwards [] with v
    unfold actualPalmMarkedAxisRawMartingale actualPalmMarkedCompensatedCount w actualPalmMarkedAxisJumpWeight
    simp_rw [hRate]
  · unfold L actualPalmMarkedAxisRawMartingale actualPalmMarkedCompensatedCount w actualPalmMarkedAxisJumpWeight
    simp_rw [hRate,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    let z:=actualPalmSiteAxis k (actualPalmDirection (actualNearestTagKind i))
    rw [show z*((actualPalmMarkedCountRegularization a t.toNNReal i:ℝ)-actualPalmMarkedIntegratedRate p i 0 t.toNNReal a)-
      z*((c i:ℝ)-actualPalmMarkedIntegratedRate p i 0 t.toNNReal a)=z*((actualPalmMarkedCountRegularization a t.toNNReal i:ℝ)-(c i:ℝ)) by ring,abs_mul]
    have hInc:|(actualPalmMarkedCountRegularization a t.toNNReal i:ℝ)-(c i:ℝ)|≤1:=by
      rcases hJ with h|⟨j,hj,_⟩
      · rw [h,sub_self,abs_zero];norm_num
      · rw [hj];by_cases hij:i=j
        · subst i; simp [actualPalmCountIncrement]
        · simp [actualPalmCountIncrement,hij]
    exact (mul_le_mul_of_nonneg_left hInc (abs_nonneg _)).trans_eq (mul_one _)
#print axioms actualPalmMarkedRawJumpLeftBound
end
end ASEPTwoPin
