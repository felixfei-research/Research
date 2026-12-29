import ASEPFiniteRangeBackwardDynkinMaximal
import ASEPFiniteRangeMarkedCylinderIntervalFourthMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeBackwardDynkinCountableFourthMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T dT:NNReal) (hDT:dT≤T)
    (times:ℕ→NNReal) (ht:∀n,times n≤dT) (ε:ℝ) (hε:0<ε):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) {a|∃n:ℕ,ε < |asepFiniteRangeBackwardEnvDynkin D ρ p V g T (times n) a| }≤
      let K:=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ (fun z=>p (-z)) V g
      let C:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ (fun z=>p (-z)) V g‖
      ENNReal.ofReal ((4*C^2*(dT:ℝ)^2+3*K^2*C*(dT:ℝ))/ε^4):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)
  let B:Set (ℕ→ℝ):={b|∃n,ε < |b n| }
  have hB:MeasurableSet B:=by
    have he:B=⋃n:ℕ,{b:ℕ→ℝ|ε < |b n| }:=by ext b;simp [B]
    rw [he]
    exact MeasurableSet.iUnion fun n=>measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply n : Measurable (fun b:ℕ→ℝ=>b n)))
  let N:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun n=>asepFiniteRangeBackwardEnvDynkin D ρ p V g T (times n) a
  let M:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>fun n=>asepFiniteRangeMarkedEnvMartingale D ρ (fun z=>p (-z)) V g (times n) a
  have hN:AEMeasurable N μ:=asepFiniteRangeBackwardDynkinCountableAEmeasurable D hD hSym ρ hρ hρ1 p hp hpos V g T times (fun n=>(ht n).trans hDT)
  have hM:Measurable M:=measurable_pi_lambda _ fun n=>
    (asepFiniteRangeMarkedEnvMartingaleAdapted D ρ (fun z=>p (-z)) V g (times n)).measurable.mono (asepFiniteRangeMarkedNaturalPastLE D _) le_rfl
  change μ (N ⁻¹' B)≤_
  rw [←Measure.map_apply_of_aemeasurable hN hB]
  change Measure.map N μ B≤_
  have HE:Measure.map N μ=Measure.map M ν:=asepFiniteRangeBackwardDynkinCountableLaw D hD hSym ρ hρ hρ1 p hp hpos V g T times (fun n=>(ht n).trans hDT)
  rw [HE,Measure.map_apply hM hB]
  apply (measure_mono (show M ⁻¹' B⊆{a|∃s:NNReal,s≤dT∧ε < |asepFiniteRangeMarkedEnvMartingale D ρ (fun z=>p (-z)) V g s a| } from by
    intro a ha; obtain ⟨n,hn⟩:=ha;exact ⟨times n,ht n,hn⟩)).trans
  have H:=asepFiniteRangeMarkedCylinderIntervalFourthMaximal D hD ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _) (asepFiniteRangeReflectRatePositiveSum D hSym p hpos) V g hg hReal 0 dT ε hε
  dsimp only at H
  have h0:∀a,asepFiniteRangeMarkedEnvMartingale D ρ (fun z=>p (-z)) V g 0 a=0:=by
    intro a;unfold asepFiniteRangeMarkedEnvMartingale asepFiniteRangeMarkedAdaptedSupIntegral; simp
  simpa only [zero_add,h0,sub_zero] using H


#print axioms asepFiniteRangeBackwardDynkinCountableFourthMaximal
end
end ASEPTwoPin
