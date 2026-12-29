import ASEPFiniteRangeCloudDynkinClosedGraphIdentity
import ASEPFiniteRangeCloudDualScaledModulus
import ASEPFiniteRangeMarkedCompletedEnvMartingaleActual
import ASEPFiniteRangeRealGraphDualProjection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCloudGraphDynkinMartingale (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (q:GlobalCloudL2×GlobalCloudL2) (hq:q∈(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure):
    ∃M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ,
      let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ M∧
      (∀t,MemLp (M t) 2 μ)∧
      (∀t,(∫a,(M t a)^2 ∂μ)≤2*(t:ℝ)*actualPalmGraphEnergy q)∧
      (∀t,∀ᵐa ∂μ,M t a=asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a t-
        asepFiniteRangeCloudEnvObs D ρ hρ hρ1 q.1 a 0-asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 q.2 t a)∧
      (∀ᵐa ∂μ,(∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))∧
        (∀t:ℝ,0<t→∃L:ℝ,Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[<] t) (𝓝 L))) :=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  obtain ⟨V,g,hg,hR,hQ⟩:=asepFiniteRangeRealGraphCylinderApproximation D hD ρ hρ hρ1 p hp hpos q hq
  let Q:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=⟨actualPalmRealGraphPair q,asepFiniteRangeRealGraphPairClosed D hD ρ hρ hρ1 p hp hpos q hq⟩
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  let u:=G Q
  have hT:Tendsto (fun n=>asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n)) atTop (𝓝 Q):=tendsto_subtype_rng.mpr hQ
  have hU:Tendsto (fun n=>G (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u):=
    G.continuous.continuousAt.tendsto.comp hT
  obtain ⟨r,hr,hAd,hL,hM,hA⟩:=asepFiniteRangeMarkedCompletedEnvMartingaleActual D hD ρ hρ hρ1 p hp hpos V g hg hR 0 u hU
  let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p V g r
  refine ⟨M,⟨hAd,fun t=>(hL t).choose.integrable (by norm_num),hM⟩,fun t=>(hL t).choose,?_,?_,
    asepFiniteRangeMarkedCompletedEnvCadlagAE D ρ hρ hρ1 p hp hpos V g r hA⟩
  · intro t
    rw [←actualPalmRealLpSquareIntegral μ _ (hL t).choose,(hL t).choose_spec.2.1]
    have hE:‖u‖^2=2*actualPalmGraphEnergy (actualPalmRealGraphPair q):=
      asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos _ Q.2
    rw [hE]
    calc
      _=2*(t:ℝ)*actualPalmGraphEnergy (actualPalmRealGraphPair q):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (asepFiniteRangeRealGraphEnergyLE D hD ρ hρ hρ1 p hp hpos q hq) (by positivity)
  · intro t
    have H (t:NNReal):∀ᵐa ∂μ,Tendsto (fun n=>asepFiniteRangeMarkedEnvMartingale D ρ p (V (r n)) (g (r n)) t a) atTop (𝓝 (M t a)):=by
      filter_upwards [hA] with a ha
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N,HN⟩:=ha t (ε/2) (by positivity)
      refine ⟨N,fun n hn=>?_⟩
      rw [Real.dist_eq]
      exact (HN n hn t le_rfl).trans_lt (by linarith)
    have h:=asepFiniteRangeCloudDynkinClosedGraphFixedAE D hD ρ hρ hρ1 p hp hpos V g hg (actualPalmRealGraphPair q) hQ M r hr H t
    change ∀ᵐa ∂μ,M t a=asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (actualPalmRealLp q.1) a t-
      asepFiniteRangeCloudEnvObs D ρ hρ hρ1 (actualPalmRealLp q.1) a 0-
      asepFiniteRangeCloudEnvAdditive D ρ hρ hρ1 (actualPalmRealLp q.2) t a at h
    simpa only [asepFiniteRangeCloudEnvObs,actualPalmCloudBernoulliRealLpProjection,asepFiniteRangeCloudEnvAdditiveRealProjection] using h

#print axioms asepFiniteRangeCloudGraphDynkinMartingale
end
end ASEPTwoPin
