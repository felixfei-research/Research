import ASEPActualPalmMarkedTaggedKVUniformBracketScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmMarkedCompletedEnvMaximalDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:ActualPalmArrowL2)
    (hU:Tendsto (fun n=>actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (M:NNReal→ActualPalmMarkedRealTimePath→ℝ)
    (hM:actualPalmMarkedNaturalMartingaleProperty (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) M)
    (hL:∀t,∃hG:MemLp (M t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp),
      Tendsto (fun n=>actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))
    (hRc:∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))
    (n:ℕ) (T:NNReal) (ε:ℝ) (he:0<ε):
    let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos
    let q:=actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n)
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      {a|∃s:NNReal,s≤T∧ε < |actualPalmMarkedEnvMartingale ρ p (V n) (g n) s a-M s a| }≤
      ENNReal.ofReal ((T:ℝ)*‖G q-u‖^2/ε^2):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let C:=actualPalmMarkedEnvMartingale ρ p (V n) (g n)
  let f:=fun t a=>C t a-M t a
  have hf:∀t,MemLp (f t) 2 μ:=fun t=>(actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos (V n) (g n) t).sub (hL t).choose
  have hAd:∀t,@StronglyMeasurable _ ℝ _ (actualPalmMarkedNaturalPast t) (f t):=fun t=>(actualPalmMarkedEnvMartingaleAdapted ρ p (V n) (g n) t).sub (hM.1 t)
  have hMar:∀s t,s≤t→∀S,@MeasurableSet _ (actualPalmMarkedNaturalPast s) S→∫a in S,f t a-f s a ∂μ=0:=by
    intro s t hst S hS
    have hI:∀v,Integrable (f v) μ:=fun v=>(hf v).integrable (by norm_num)
    rw [integral_sub (hI t).integrableOn (hI s).integrableOn]
    unfold f C
    rw [integral_sub (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos (V n) (g n) t).integrableOn (hM.2.1 t).integrableOn,
      integral_sub (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos (V n) (g n) s).integrableOn (hM.2.1 s).integrableOn,
      (actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos (V n) (g n) (hg n)).2.2 s t hst S hS,hM.2.2 s t hst S hS,sub_self]
  have hRc':∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>f v.toNNReal a) (𝓝[≥] t) (𝓝 (f t.toNNReal a)):=by
    filter_upwards [actualPalmMarkedEnvMartingaleRightContinuousAE ρ hρ hρ1 p hp hpos (V n) (g n),hRc] with a h1 h2
    intro t ht
    exact (h1 t ht).sub (h2 t ht)
  have H:=actualPalmL2RightContinuousMaximal μ actualPalmMarkedNaturalPast actualPalmMarkedNaturalPastMono actualPalmMarkedNaturalPastLE f hf hAd hMar hRc' ε he T
  unfold f C at H
  rw [actualPalmMarkedPhysicalMartingaleLimitDistance ρ hρ hρ1 p hp hpos V g hg hR u hU T (M T) (hL T).choose (hL T).choose_spec n] at H
  exact H

#print axioms actualPalmMarkedCompletedEnvMaximalDistance
end
end ASEPTwoPin
