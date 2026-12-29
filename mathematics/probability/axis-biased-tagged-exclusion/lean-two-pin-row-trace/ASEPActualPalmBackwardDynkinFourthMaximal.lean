import ASEPActualPalmMarkedCylinderIntervalFourthMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmBackwardDynkinCountableFourthMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T D:NNReal) (hDT:D≤T)
    (times:ℕ→NNReal) (ht:∀n,times n≤D) (ε:ℝ) (hε:0<ε):
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) {a|∃n:ℕ,ε < |actualPalmBackwardEnvDynkin ρ p V g T (times n) a| }≤
      let K:=actualPalmMarkedCylinderIncrementBoundConst ρ (actualPalmReflectRate p) V g
      let C:=‖actualPalmMarkedCylinderBracketObs ρ (actualPalmReflectRate p) V g‖
      ENNReal.ofReal ((4*C^2*(D:ℝ)^2+3*K^2*C*(D:ℝ))/ε^4):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let ν:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp)
  let B:Set (ℕ→ℝ):={b|∃n,ε < |b n| }
  have hB:MeasurableSet B:=by
    have he:B=⋃n:ℕ,{b:ℕ→ℝ|ε < |b n| }:=by ext b;simp [B]
    rw [he]
    exact MeasurableSet.iUnion fun n=>measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply n : Measurable (fun b:ℕ→ℝ=>b n)))
  let N:=fun a:ActualPalmMarkedRealTimePath=>fun n=>actualPalmBackwardEnvDynkin ρ p V g T (times n) a
  let M:=fun a:ActualPalmMarkedRealTimePath=>fun n=>actualPalmMarkedEnvMartingale ρ (actualPalmReflectRate p) V g (times n) a
  have hN:AEMeasurable N μ:=actualPalmBackwardDynkinCountableAEmeasurable ρ hρ hρ1 p hp hpos V g T times (fun n=>(ht n).trans hDT)
  have hM:Measurable M:=measurable_pi_lambda _ fun n=>
    (actualPalmMarkedEnvMartingaleAdapted ρ (actualPalmReflectRate p) V g (times n)).measurable.mono (actualPalmMarkedNaturalPastLE _) le_rfl
  change μ (N ⁻¹' B)≤_
  rw [←Measure.map_apply_of_aemeasurable hN hB]
  change Measure.map N μ B≤_
  have HE:Measure.map N μ=Measure.map M ν:=actualPalmBackwardDynkinCountableLaw ρ hρ hρ1 p hp hpos V g T times (fun n=>(ht n).trans hDT)
  rw [HE,Measure.map_apply hM hB]
  apply (measure_mono (show M ⁻¹' B⊆{a|∃s:NNReal,s≤D∧ε < |actualPalmMarkedEnvMartingale ρ (actualPalmReflectRate p) V g s a| } from by
    intro a ha; obtain ⟨n,hn⟩:=ha;exact ⟨times n,ht n,hn⟩)).trans
  have H:=actualPalmMarkedCylinderIntervalFourthMaximal ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) (actualPalmReflectRatePositiveSum p hp hpos) V g hg hReal 0 D ε hε
  dsimp only at H
  have h0:∀a,actualPalmMarkedEnvMartingale ρ (actualPalmReflectRate p) V g 0 a=0:=by
    intro a;unfold actualPalmMarkedEnvMartingale actualPalmMarkedAdaptedSupIntegral; simp
  simpa only [zero_add,h0,sub_zero] using H


#print axioms actualPalmBackwardDynkinCountableFourthMaximal
end
end ASEPTwoPin
