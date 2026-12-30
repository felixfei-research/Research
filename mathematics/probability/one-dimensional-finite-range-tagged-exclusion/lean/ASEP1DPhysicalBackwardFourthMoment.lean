import ASEP1DRankMartingaleFourthTerminal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem finiteRangeEnvMartingale_fourthIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈D,p z) (V:Finset Site) (g:Finset Site→ℂ) (T:NNReal):
    Integrable (fun a=>(asepFiniteRangeMarkedEnvMartingale D ρ p V g T a)^4) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g T
  let B:=2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+(T:ℝ)*‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖
  have hB:∀ᵐa∂μ,|M a|≤B:=by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleBoundAE D ρ hρ hρ1 p hp hpos V g] with a ha
    exact ha T
  have hM:StronglyMeasurable M:=(asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g T).mono (asepFiniteRangeMarkedNaturalPastLE _ _)
  exact Integrable.of_bound (hM.pow 4).aestronglyMeasurable (B^4) (by filter_upwards [hB] with a ha;simp only [Real.norm_eq_abs,Pi.pow_apply,abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) ha _)
theorem finiteRangeBackwardDynkin_fourthLaw (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈D,p z)
    (V:Finset Site) (g:Finset Site→ℂ) (T:NNReal):
    Integrable (fun a=>(asepFiniteRangeBackwardEnvDynkin D ρ p V g T T a)^4) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)∧
    (∫a,(asepFiniteRangeBackwardEnvDynkin D ρ p V g T T a)^4∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      ∫a,(asepFiniteRangeMarkedEnvMartingale D ρ (fun z=>p (-z)) V g T a)^4∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _)
  let N:=fun a:ASEPFiniteRangeMarkedRealTimePath D=>fun _:ℕ=>asepFiniteRangeBackwardEnvDynkin D ρ p V g T T a
  let M:=fun a:ASEPFiniteRangeMarkedRealTimePath D=>fun _:ℕ=>asepFiniteRangeMarkedEnvMartingale D ρ (fun z=>p (-z)) V g T a
  let φ:=fun x:ℕ→ℝ=>(x 0)^4
  have hφ:Measurable φ:=(measurable_pi_apply 0).pow_const 4
  have hN:AEMeasurable N μ:=asepFiniteRangeBackwardDynkinCountableAEmeasurable D hD hSym ρ hρ hρ1 p hp hpos V g T (fun _=>T) (fun _=>le_rfl)
  have hM:Measurable M:=measurable_pi_lambda _ (fun _=>(asepFiniteRangeMarkedEnvMartingaleAdapted D ρ (fun z=>p (-z)) V g T).measurable.mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)
  have hLaw:Measure.map N μ=Measure.map M ν:=asepFiniteRangeBackwardDynkinCountableLaw D hD hSym ρ hρ hρ1 p hp hpos V g T (fun _=>T) (fun _=>le_rfl)
  have hMI:Integrable (φ∘M) ν:=finiteRangeEnvMartingale_fourthIntegrable D ρ hρ hρ1 (fun z=>p (-z)) (fun z=>hp _) (asepFiniteRangeReflectRatePositiveSum D hSym p hpos) V g T
  have hI:Integrable φ (Measure.map N μ):=by rw [hLaw];exact (integrable_map_measure hφ.aestronglyMeasurable hM.aemeasurable).mpr hMI
  refine ⟨hI.comp_aemeasurable hN,?_⟩
  change (∫a,φ (N a)∂μ)=∫a,φ (M a)∂ν
  rw [←integral_map hN hφ.aestronglyMeasurable,hLaw,integral_map hM.aemeasurable hφ.aestronglyMeasurable]
#print axioms finiteRangeEnvMartingale_fourthIntegrable
#print axioms finiteRangeBackwardDynkin_fourthLaw
end
end ASEP1D
