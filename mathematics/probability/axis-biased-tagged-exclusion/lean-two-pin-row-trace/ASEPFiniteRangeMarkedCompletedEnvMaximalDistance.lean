import ASEPFiniteRangeMarkedPhysicalFixedTimeApproximation
import ASEPActualPalmMarkedCompletedEnvMaximalDistance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedCompletedEnvMaximalDistance (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V:ℕ→Finset Site) (g:ℕ→Finset Site→ℂ) (hg:∀n B,¬B⊆V n→g n B=0)
    (hR:∀n η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V n) (g n) η).im=0)
    (u:(ASEPFiniteRangeArrowL2 D))
    (hU:Tendsto (fun n=>asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n))) atTop (𝓝 u))
    (M:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ)
    (hM:asepFiniteRangeMarkedNaturalMartingaleProperty D (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) M)
    (hL:∀t,∃hG:MemLp (M t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp),
      Tendsto (fun n=>asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos (V n) (g n) t) atTop (𝓝 (hG.toLp _)))
    (hRc:∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:ℝ,0≤t→
      Tendsto (fun v:ℝ=>M v.toNNReal a) (𝓝[≥] t) (𝓝 (M t.toNNReal a)))
    (n:ℕ) (T:NNReal) (ε:ℝ) (he:0<ε):
    let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
    let q:=asepFiniteRangeMarkedCylinderGraphVector D ρ p (V n) (g n) (hg n)
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      {a|∃s:NNReal,s≤T∧ε < |asepFiniteRangeMarkedEnvMartingale D ρ p (V n) (g n) s a-M s a| }≤
      ENNReal.ofReal ((T:ℝ)*‖G q-u‖^2/ε^2):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let C:=asepFiniteRangeMarkedEnvMartingale D ρ p (V n) (g n)
  let f:=fun t a=>C t a-M t a
  have hf:∀t,MemLp (f t) 2 μ:=fun t=>(asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos (V n) (g n) t).sub (hL t).choose
  have hAd:∀t,@StronglyMeasurable _ ℝ _ ((asepFiniteRangeMarkedNaturalPast D) t) (f t):=fun t=>(asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p (V n) (g n) t).sub (hM.1 t)
  have hMar:∀s t,s≤t→∀S,@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) S→∫a in S,f t a-f s a ∂μ=0:=by
    intro s t hst S hS
    have hI:∀v,Integrable (f v) μ:=fun v=>(hf v).integrable (by norm_num)
    rw [integral_sub (hI t).integrableOn (hI s).integrableOn]
    unfold f C
    rw [integral_sub (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos (V n) (g n) t).integrableOn (hM.2.1 t).integrableOn,
      integral_sub (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos (V n) (g n) s).integrableOn (hM.2.1 s).integrableOn,
      (asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos (V n) (g n) (hg n)).2.2 s t hst S hS,hM.2.2 s t hst S hS,sub_self]
  have hRc':∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>f v.toNNReal a) (𝓝[≥] t) (𝓝 (f t.toNNReal a)):=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos (V n) (g n),hRc] with a h1 h2
    intro t ht
    exact (h1 t ht).sub (h2 t ht)
  have H:=actualPalmL2RightContinuousMaximal μ (asepFiniteRangeMarkedNaturalPast D) (asepFiniteRangeMarkedNaturalPastMono D) (asepFiniteRangeMarkedNaturalPastLE D) f hf hAd hMar hRc' ε he T
  unfold f C at H
  rw [asepFiniteRangeMarkedPhysicalMartingaleLimitDistance D hD ρ hρ hρ1 p hp hpos V g hg hR u hU T (M T) (hL T).choose (hL T).choose_spec n] at H
  exact H

#print axioms asepFiniteRangeMarkedCompletedEnvMaximalDistance
end
end ASEPTwoPin
