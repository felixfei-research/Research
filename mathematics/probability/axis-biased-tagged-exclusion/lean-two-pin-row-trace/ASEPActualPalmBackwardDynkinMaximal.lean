import ASEPActualPalmBackwardEnvironmentDynkin
import ASEPActualPalmMarkedRightContinuousMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmMarkedEnvCylinderMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal) (ε:ℝ) (hε:0<ε):
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) {a|∃s:NNReal,s≤T∧ε < |actualPalmMarkedEnvMartingale ρ p V g s a| }≤
      ENNReal.ofReal ((-2*(inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderGeneratorLp ρ p V g hg)).re)*(T:ℝ)/ε^2):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let M:=actualPalmMarkedEnvMartingale ρ p V g
  have hM:=actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos V g hg
  have hMar:∀s t,s≤t→∀B,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→∫a in B,M t a-M s a ∂μ=0:=by
    intro s t hst B hB
    rw [integral_sub (hM.2.1 t).integrableOn (hM.2.1 s).integrableOn,hM.2.2 s t hst B hB,sub_self]
  have H:=actualPalmL2RightContinuousMaximal μ actualPalmMarkedNaturalPast actualPalmMarkedNaturalPastMono actualPalmMarkedNaturalPastLE M
    (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g) hM.1 hMar
    (actualPalmMarkedEnvMartingaleRightContinuousAE ρ hρ hρ1 p hp hpos V g) ε hε T
  unfold M at H
  rw [actualPalmMarkedEnvMartingaleExactEnergy ρ hρ hρ1 p hp hpos V g hg hReal T] at H
  exact H

theorem actualPalmBackwardDynkinCountableAEmeasurable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (r:NNReal) (times:ℕ→NNReal) (ht:∀n,times n≤r):
    AEMeasurable (fun a:ActualPalmMarkedRealTimePath=>fun n=>actualPalmBackwardEnvDynkin ρ p V g r (times n) a)
      (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let G:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport V)
    (actualPalmCylinderGenerator ρ (actualPalmReflectRate p) V g)
  let H:=fun b:ActualPalmIntervalPath r=>fun n=>actualPalmIntervalDynkin F G r (times n) (ht n) b
  have hH:Measurable H:=measurable_pi_lambda _ fun n=>actualPalmIntervalDynkinMeasurable F G r _ _
  apply (hH.comp (actualPalmMarkedEnvReversedIntervalPathMeasurable r)).aemeasurable.congr
  have HA':∀ᵐa ∂μ,∀n:ℕ,H (actualPalmMarkedEnvReversedIntervalPath r a) n=actualPalmBackwardEnvDynkin ρ p V g r (times n) a:=by
    rw [ae_all_iff]
    exact fun n=>actualPalmIntervalDynkinBackwardAE ρ hρ hρ1 p hp hpos V g r (times n) (ht n)
  filter_upwards [HA'] with a ha
  funext n
  exact ha n

theorem actualPalmBackwardDynkinCountableMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal)
    (times:ℕ→NNReal) (ht:∀n,times n≤T) (ε:ℝ) (hε:0<ε):
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) {a|∃n:ℕ,ε < |actualPalmBackwardEnvDynkin ρ p V g T (times n) a| }≤
      ENNReal.ofReal ((-2*(inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderGeneratorLp ρ (actualPalmReflectRate p) V g hg)).re)*(T:ℝ)/ε^2):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp)
  let B:Set (ℕ→ℝ):={b|∃n,ε < |b n| }
  have hB:MeasurableSet B:=by
    have he:B=⋃n:ℕ,{b:ℕ→ℝ|ε < |b n| }:=by ext b;simp [B]
    rw [he]
    exact MeasurableSet.iUnion fun n=>measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply n : Measurable (fun b:ℕ→ℝ=>b n)))
  let N:=fun a:ActualPalmMarkedRealTimePath=>fun n=>actualPalmBackwardEnvDynkin ρ p V g T (times n) a
  let M:=fun a:ActualPalmMarkedRealTimePath=>fun n=>actualPalmMarkedEnvMartingale ρ (actualPalmReflectRate p) V g (times n) a
  have hN:AEMeasurable N μ:=actualPalmBackwardDynkinCountableAEmeasurable ρ hρ hρ1 p hp hpos V g T times ht
  have hM:Measurable M:=measurable_pi_lambda _ fun n=>
    (actualPalmMarkedEnvMartingaleAdapted ρ (actualPalmReflectRate p) V g (times n)).measurable.mono (actualPalmMarkedNaturalPastLE _) le_rfl
  change μ (N ⁻¹' B)≤_
  rw [←Measure.map_apply_of_aemeasurable hN hB]
  change Measure.map N μ B≤_
  have HE:Measure.map N μ=Measure.map M ν:=actualPalmBackwardDynkinCountableLaw ρ hρ hρ1 p hp hpos V g T times ht
  rw [HE,Measure.map_apply hM hB]
  apply (measure_mono (show M ⁻¹' B⊆{a|∃s:NNReal,s≤T∧ε < |actualPalmMarkedEnvMartingale ρ (actualPalmReflectRate p) V g s a| } from by
    intro a ha; obtain ⟨n,hn⟩:=ha;exact ⟨times n,ht n,hn⟩)).trans
  exact actualPalmMarkedEnvCylinderMaximal ρ hρ hρ1 _ _ (actualPalmReflectRatePositiveSum p hp hpos) V g hg hReal T ε hε

#print axioms actualPalmMarkedEnvCylinderMaximal
#print axioms actualPalmBackwardDynkinCountableAEmeasurable
#print axioms actualPalmBackwardDynkinCountableMaximal
end
end ASEPTwoPin
