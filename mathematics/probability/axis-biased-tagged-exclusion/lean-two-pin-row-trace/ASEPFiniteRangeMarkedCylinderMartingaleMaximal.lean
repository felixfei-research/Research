import ASEPFiniteRangeMarkedCylinderMartingaleRightContinuous
import ASEPActualPalmMarkedRightContinuousMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedEnvMartingaleMaximalDistance (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T:NNReal) (ε:ℝ) (hε:0<ε):
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
    let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp W h hh,asepFiniteRangeCylinderGeneratorLp ρ D p W h hh)
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)
      {a | ∃s:NNReal,s≤T∧ε < |asepFiniteRangeMarkedEnvMartingale D ρ p V g s a-asepFiniteRangeMarkedEnvMartingale D ρ p W h s a|}≤
      ENNReal.ofReal (2*(T:ℝ)*actualPalmGraphEnergy (q-r)/ε^2):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let f:=fun t:NNReal=>fun a=>asepFiniteRangeMarkedEnvMartingale D ρ p V g t a-asepFiniteRangeMarkedEnvMartingale D ρ p W h t a
  have hf:∀t,MemLp (f t) 2 μ:=fun t=>(asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g t).sub (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos W h t)
  have hAd:∀t,@StronglyMeasurable _ ℝ _ ((asepFiniteRangeMarkedNaturalPast D) t) (f t):=fun t=>(asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g t).sub (asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p W h t)
  have hM:∀s t,s≤t→∀B,@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) B→∫a in B,f t a-f s a ∂μ=0:=by
    intro s t hst B hB
    have hI:∀v,Integrable (f v) μ:=fun v=>(hf v).integrable (by norm_num)
    rw [integral_sub (hI t).integrableOn (hI s).integrableOn]
    unfold f
    rw [integral_sub (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g t).integrableOn (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos W h t).integrableOn,
        integral_sub (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g s).integrableOn (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos W h s).integrableOn,
        (asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos V g hg).2.2 s t hst B hB,
        (asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos W h hh).2.2 s t hst B hB,sub_self]
  have hR:∀ᵐa∂μ,∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>f v.toNNReal a) (𝓝[≥] t) (𝓝 (f t.toNNReal a)):=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos V g,
      asepFiniteRangeMarkedEnvMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos W h] with a h1 h2
    intro t ht
    exact (h1 t ht).sub (h2 t ht)
  have H:=actualPalmL2RightContinuousMaximal μ (asepFiniteRangeMarkedNaturalPast D) (asepFiniteRangeMarkedNaturalPastMono D) (asepFiniteRangeMarkedNaturalPastLE D) f hf hAd hM hR ε hε T
  unfold f at H
  rw [asepFiniteRangeMarkedCylinderMartingaleDistance D hD ρ hρ hρ1 p hp hpos V W g h hg hh hRg hRh T] at H
  exact H

#print axioms asepFiniteRangeMarkedEnvMartingaleMaximalDistance
end
end ASEPTwoPin
