import ASEPActualPalmCloudDynkinClosedGraphIdentity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmCloudGraphDynkinMartingale (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(actualPalmCylinderGraph ρ p).topologicalClosure):
    ∃M:NNReal→ActualPalmMarkedRealTimePath→ℝ,
      let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
      actualPalmMarkedNaturalMartingaleProperty μ M∧
      (∀t,MemLp (M t) 2 μ)∧
      (∀t,(∫a,(M t a)^2 ∂μ)≤2*(t:ℝ)*actualPalmGraphEnergy q)∧
      (∀t,∀ᵐa ∂μ,M t a=actualPalmCloudEnvObs ρ hρ hρ1 q.1 a t-
        actualPalmCloudEnvObs ρ hρ hρ1 q.1 a 0-actualPalmCloudEnvAdditive ρ hρ hρ1 q.2 t a)∧
      (∀ᵐa ∂μ,(∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))∧
        (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[<] t) (𝓝 L))) :=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  obtain ⟨V,g,hg,hR,hQ⟩:=actualPalmRealGraphCylinderApproximation ρ hρ hρ1 p hp hpos q hq
  let Q:(actualPalmCylinderGraph ρ p).topologicalClosure:=⟨actualPalmRealGraphPair q,actualPalmRealGraphPairClosed ρ hρ hρ1 p hp hpos q hq⟩
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
  let u:=G Q
  have hT:Tendsto (fun n=>actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n)) atTop (𝓝 Q):=tendsto_subtype_rng.mpr hQ
  have hU:Tendsto (fun n=>G (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u):=
    G.continuous.continuousAt.tendsto.comp hT
  obtain ⟨r,hr,hAd,hL,hM,hA⟩:=actualPalmMarkedCompletedEnvMartingaleActual ρ hρ hρ1 p hp hpos V g hg hR 0 u hU
  let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
  refine ⟨M,⟨hAd,fun t=>(hL t).choose.integrable (by norm_num),hM⟩,fun t=>(hL t).choose,?_,?_,
    actualPalmMarkedCompletedEnvCadlagAE ρ hρ hρ1 p hp hpos V g r hA⟩
  · intro t
    rw [←actualPalmRealLpSquareIntegral μ _ (hL t).choose,(hL t).choose_spec.2.1]
    have hE:‖u‖^2=2*actualPalmGraphEnergy (actualPalmRealGraphPair q):=
      actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 p hp hpos _ Q.2
    rw [hE]
    calc
      _=2*(t:ℝ)*actualPalmGraphEnergy (actualPalmRealGraphPair q):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (actualPalmRealGraphEnergyLE ρ hρ hρ1 p hp hpos q hq) (by positivity)
  · intro t
    have H (t:NNReal):∀ᵐa ∂μ,Tendsto (fun n=>actualPalmMarkedEnvMartingale ρ p (V (r n)) (g (r n)) t a) atTop (𝓝 (M t a)):=by
      filter_upwards [hA] with a ha
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N,HN⟩:=ha t (ε/2) (by positivity)
      refine ⟨N,fun n hn=>?_⟩
      rw [Real.dist_eq]
      exact (HN n hn t le_rfl).trans_lt (by linarith)
    have h:=actualPalmCloudDynkinClosedGraphFixedAE ρ hρ hρ1 p hp hpos V g hg (actualPalmRealGraphPair q) hQ M r hr H t
    change ∀ᵐa ∂μ,M t a=actualPalmCloudEnvObs ρ hρ hρ1 (actualPalmRealLp q.1) a t-
      actualPalmCloudEnvObs ρ hρ hρ1 (actualPalmRealLp q.1) a 0-
      actualPalmCloudEnvAdditive ρ hρ hρ1 (actualPalmRealLp q.2) t a at h
    simpa only [actualPalmCloudEnvObs,actualPalmCloudBernoulliRealLpProjection,actualPalmCloudEnvAdditiveRealProjection] using h

#print axioms actualPalmCloudGraphDynkinMartingale
end
end ASEPTwoPin
