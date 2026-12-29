import ASEPActualPalmMarkedRightContinuousMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMarkedEnvMartingaleMaximalDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T:NNReal) (ε:ℝ) (hε:0<ε):
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)
    let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp W h hh,actualPalmCylinderGeneratorLp ρ p W h hh)
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)
      {a | ∃s:NNReal,s≤T∧ε < |actualPalmMarkedEnvMartingale ρ p V g s a-actualPalmMarkedEnvMartingale ρ p W h s a|}≤
      ENNReal.ofReal (2*(T:ℝ)*actualPalmGraphEnergy (q-r)/ε^2):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let f:=fun t:NNReal=>fun a=>actualPalmMarkedEnvMartingale ρ p V g t a-actualPalmMarkedEnvMartingale ρ p W h t a
  have hf:∀t,MemLp (f t) 2 μ:=fun t=>(actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g t).sub (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos W h t)
  have hAd:∀t,@StronglyMeasurable _ ℝ _ (actualPalmMarkedNaturalPast t) (f t):=fun t=>(actualPalmMarkedEnvMartingaleAdapted ρ p V g t).sub (actualPalmMarkedEnvMartingaleAdapted ρ p W h t)
  have hM:∀s t,s≤t→∀B,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→∫a in B,f t a-f s a ∂μ=0:=by
    intro s t hst B hB
    have hI:∀v,Integrable (f v) μ:=fun v=>(hf v).integrable (by norm_num)
    rw [integral_sub (hI t).integrableOn (hI s).integrableOn]
    unfold f
    rw [integral_sub (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g t).integrableOn (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos W h t).integrableOn,
        integral_sub (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g s).integrableOn (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos W h s).integrableOn,
        (actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos V g hg).2.2 s t hst B hB,
        (actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos W h hh).2.2 s t hst B hB,sub_self]
  have hR:∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>f v.toNNReal a) (𝓝[≥] t) (𝓝 (f t.toNNReal a)):=by
    filter_upwards [actualPalmMarkedEnvMartingaleRightContinuousAE ρ hρ hρ1 p hp hpos V g,
      actualPalmMarkedEnvMartingaleRightContinuousAE ρ hρ hρ1 p hp hpos W h] with a h1 h2
    intro t ht
    exact (h1 t ht).sub (h2 t ht)
  have H:=actualPalmL2RightContinuousMaximal μ actualPalmMarkedNaturalPast actualPalmMarkedNaturalPastMono actualPalmMarkedNaturalPastLE f hf hAd hM hR ε hε T
  unfold f at H
  rw [actualPalmMarkedCylinderMartingaleDistance ρ hρ hρ1 p hp hpos V W g h hg hh hRg hRh T] at H
  exact H

#print axioms actualPalmMarkedEnvMartingaleMaximalDistance
end
end ASEPTwoPin
