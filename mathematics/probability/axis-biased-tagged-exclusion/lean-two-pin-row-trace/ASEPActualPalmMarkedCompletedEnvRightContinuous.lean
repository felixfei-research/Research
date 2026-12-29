import ASEPActualPalmMarkedCompletedEnvMartingaleActual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmUniformLimitRightContinuous (F:ℕ→NNReal→ℝ) (M:NNReal→ℝ)
    (hA:∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|F n t-M t|≤ε)
    (hcont:∀(n:ℕ) (t:ℝ),0≤t→Tendsto (fun v:ℝ=>F n v.toNNReal) (𝓝[≥] t) (𝓝 (F n t.toNNReal))):
    ∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal) (𝓝[≥] t) (𝓝 (M t.toNNReal)):=by
  intro t ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let T:NNReal:=(t+1).toNNReal
  have htT:t.toNNReal≤T:=Real.toNNReal_mono (by linarith)
  obtain ⟨N,HN⟩:=hA T (ε/4) (by positivity)
  have hR0:=Metric.tendsto_nhds.mp (hcont N t ht) (ε/4) (by positivity)
  have hNear:∀ᶠv:ℝ in 𝓝[≥] t,v<t+1:=(eventually_lt_nhds (by linarith:t<t+1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hR0,hNear] with v hv hnear
  have hvT:v.toNNReal≤T:=Real.toNNReal_mono hnear.le
  have H1:=HN N le_rfl v.toNNReal hvT
  have H2:=HN N le_rfl t.toNNReal htT
  rw [Real.dist_eq] at hv ⊢
  have H3:|M v.toNNReal-F N v.toNNReal|≤ε/4:=by rwa [abs_sub_comm]
  have H4:=abs_sub_le (M v.toNNReal) (F N v.toNNReal) (M t.toNNReal)
  have H5:=abs_sub_le (F N v.toNNReal) (F N t.toNNReal) (M t.toNNReal)
  linarith

theorem actualPalmMarkedCompletedEnvRightContinuousAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (r:ℕ→ℕ)
    (hA:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,
      ∀T:NNReal,∀ε:ℝ,0<ε→∃N:ℕ,∀n≥N,∀t≤T,|actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a-
        actualPalmMarkedCompletedEnvMartingale ρ p V g r t a|≤ε):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>actualPalmMarkedCompletedEnvMartingale ρ p V g r v.toNNReal a) (𝓝[≥] t)
        (𝓝 (actualPalmMarkedCompletedEnvMartingale ρ p V g r t.toNNReal a)):=by
  have H:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀n:ℕ,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) v.toNNReal a) (𝓝[≥] t)
        (𝓝 (actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t.toNNReal a)):=by
    rw [ae_all_iff];intro n
    exact actualPalmMarkedEnvMartingaleRightContinuousAE ρ hρ hρ1 p hp hpos (V (r n)) (g (r n))
  filter_upwards [hA,H] with a ha hc
  exact actualPalmUniformLimitRightContinuous _ _ ha hc

#print axioms actualPalmUniformLimitRightContinuous
#print axioms actualPalmMarkedCompletedEnvRightContinuousAE
end
end ASEPTwoPin
