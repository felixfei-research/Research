import ASEPFiniteRangeBackwardEnvironmentDynkin
import ASEPFiniteRangeMarkedCylinderMartingaleMaximal
open scoped NNReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeMarkedEnvCylinderMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal) (ε:ℝ) (hε:0<ε):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) {a|∃s:NNReal,s≤T∧ε < |asepFiniteRangeMarkedEnvMartingale D ρ p V g s a| }≤
      ENNReal.ofReal ((-2*(inner ℂ (actualPalmCylinderLp V g hg) (asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)).re)*(T:ℝ)/ε^2):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g
  have hM:=asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos V g hg
  have hMar:∀s t,s≤t→∀B,@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→∫a in B,M t a-M s a ∂μ=0:=by
    intro s t hst B hB
    rw [integral_sub (hM.2.1 t).integrableOn (hM.2.1 s).integrableOn,hM.2.2 s t hst B hB,sub_self]
  have H:=actualPalmL2RightContinuousMaximal μ (asepFiniteRangeMarkedNaturalPast D) (asepFiniteRangeMarkedNaturalPastMono D) (asepFiniteRangeMarkedNaturalPastLE D) M
    (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g) hM.1 hMar
    (asepFiniteRangeMarkedEnvMartingaleRightContinuousAE D ρ hρ hρ1 p hp hpos V g) ε hε T
  unfold M at H
  rw [asepFiniteRangeMarkedEnvMartingaleExactEnergy D hD ρ hρ hρ1 p hp hpos V g hg hReal T] at H
  exact H

theorem asepFiniteRangeBackwardDynkinCountableAEmeasurable (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (r:NNReal) (times:ℕ→NNReal) (ht:∀n,times n≤r):
    AEMeasurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun n=>asepFiniteRangeBackwardEnvDynkin D ρ p V g r (times n) a)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V g
  let G:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D V)
    (asepFiniteRangeCylinderGenerator ρ D (fun z=>p (-z)) V g)
  let H:=fun b:ActualPalmIntervalPath r=>fun n=>actualPalmIntervalDynkin F G r (times n) (ht n) b
  have hH:Measurable H:=measurable_pi_lambda _ fun n=>actualPalmIntervalDynkinMeasurable F G r _ _
  apply (hH.comp (asepFiniteRangeMarkedEnvReversedIntervalPathMeasurable D r)).aemeasurable.congr
  have HA':∀ᵐa ∂μ,∀n:ℕ,H (asepFiniteRangeMarkedEnvReversedIntervalPath D r a) n=asepFiniteRangeBackwardEnvDynkin D ρ p V g r (times n) a:=by
    rw [ae_all_iff]
    exact fun n=>asepFiniteRangeIntervalDynkinBackwardAE D hD hSym ρ hρ hρ1 p hp hpos V g r (times n) (ht n)
  filter_upwards [HA'] with a ha
  funext n
  exact ha n

theorem asepFiniteRangeBackwardDynkinCountableMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal)
    (times:ℕ→NNReal) (ht:∀n,times n≤T) (ε:ℝ) (hε:0<ε):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) {a|∃n:ℕ,ε < |asepFiniteRangeBackwardEnvDynkin D ρ p V g T (times n) a| }≤
      ENNReal.ofReal ((-2*(inner ℂ (actualPalmCylinderLp V g hg) (asepFiniteRangeCylinderGeneratorLp ρ D (fun z=>p (-z)) V g hg)).re)*(T:ℝ)/ε^2):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)
  let B:Set (ℕ→ℝ):={b|∃n,ε < |b n| }
  have hB:MeasurableSet B:=by
    have he:B=⋃n:ℕ,{b:ℕ→ℝ|ε < |b n| }:=by ext b;simp [B]
    rw [he]
    exact MeasurableSet.iUnion fun n=>measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply n : Measurable (fun b:ℕ→ℝ=>b n)))
  let N:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun n=>asepFiniteRangeBackwardEnvDynkin D ρ p V g T (times n) a
  let M:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun n=>asepFiniteRangeMarkedEnvMartingale D ρ (fun z=>p (-z)) V g (times n) a
  have hN:AEMeasurable N μ:=asepFiniteRangeBackwardDynkinCountableAEmeasurable D hD hSym ρ hρ hρ1 p hp hpos V g T times ht
  have hM:Measurable M:=measurable_pi_lambda _ fun n=>
    (asepFiniteRangeMarkedEnvMartingaleAdapted D ρ (fun z=>p (-z)) V g (times n)).measurable.mono (asepFiniteRangeMarkedNaturalPastLE D _) le_rfl
  change μ (N ⁻¹' B)≤_
  rw [←Measure.map_apply_of_aemeasurable hN hB]
  change Measure.map N μ B≤_
  have HE:Measure.map N μ=Measure.map M ν:=asepFiniteRangeBackwardDynkinCountableLaw D hD hSym ρ hρ hρ1 p hp hpos V g T times ht
  rw [HE,Measure.map_apply hM hB]
  apply (measure_mono (show M ⁻¹' B⊆{a|∃s:NNReal,s≤T∧ε < |asepFiniteRangeMarkedEnvMartingale D ρ (fun z=>p (-z)) V g s a| } from by
    intro a ha; obtain ⟨n,hn⟩:=ha;exact ⟨times n,ht n,hn⟩)).trans
  exact asepFiniteRangeMarkedEnvCylinderMaximal D hD ρ hρ hρ1 _ _ (asepFiniteRangeReflectRatePositiveSum D hSym p hpos) V g hg hReal T ε hε

#print axioms asepFiniteRangeMarkedEnvCylinderMaximal
#print axioms asepFiniteRangeBackwardDynkinCountableAEmeasurable
#print axioms asepFiniteRangeBackwardDynkinCountableMaximal
end
end ASEPTwoPin
