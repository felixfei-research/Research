import ASEPActualPalmMarkedCompletedBracketUniformL1
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmProbabilityIntegralAbsFromSquare {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (l:Filter ι) (f:ι→Ω→ℝ) (hF:∀i,MemLp (f i) 2 μ)
    (hL:Tendsto (fun i=>∫a,(f i a)^2 ∂μ) l (𝓝 0)):
    Tendsto (fun i=>∫a,|f i a| ∂μ) l (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hL.eventually (eventually_lt_nhds (sq_pos_of_pos hε))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun a=>abs_nonneg _)]
  have hSq:Integrable (fun a=>(f i a)^2) μ:=(memLp_two_iff_integrable_sq (hF i).aestronglyMeasurable).mp (hF i)
  have hAbs:Integrable (fun a=>|f i a|) μ:=((hF i).integrable (by norm_num)).abs
  have H:(∫a,2*ε*|f i a| ∂μ)≤∫a,ε^2+(f i a)^2 ∂μ:=by
    apply integral_mono ((hAbs.const_mul _)) ((integrable_const _).add hSq)
    intro a
    have H:=sq_nonneg (|f i a|-ε)
    rw [show (|f i a|-ε)^2=|f i a|^2-2*ε*|f i a|+ε^2 by ring,sq_abs] at H
    change 2*ε*|f i a|≤ε^2+(f i a)^2
    linarith
  rw [integral_const_mul,integral_add (integrable_const _) hSq,integral_const,measureReal_univ_eq_one,one_smul] at H
  by_contra! h
  have H2:=mul_le_mul_of_nonneg_left h (show 0≤2*ε by positivity)
  nlinarith

theorem actualPalmMarkedCorrectedBracketScalingL1 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    Tendsto (fun T:ℝ=>∫a,|T⁻¹*actualPalmMarkedCorrectedCylinderBracket ρ p k V g T.toNNReal a-
      ‖actualPalmRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2|
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let B:=actualPalmMarkedCorrectedCylinderBracket ρ p k V g
  let c:=‖actualPalmRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2
  let C:=actualPalmMarkedCorrectedBracketObs ρ p k V g
  have hBt (T:NNReal):MemLp (B T) 2 μ:=by
    apply (actualPalmMarkedSupIntegratedL2 μ C 0 T).ae_eq
    filter_upwards [actualPalmMarkedCorrectedBracketObsIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact (ha T).symm
  have hF (T:ℝ):MemLp (fun a=>T⁻¹*B T.toNNReal a-c) 2 μ:=((hBt T.toNNReal).const_mul _).sub (memLp_const _)
  exact actualPalmProbabilityIntegralAbsFromSquare μ atTop _ hF (actualPalmMarkedCorrectedBracketScalingL2 ρ hρ hρ1 p hp hpos k V g hg hR)
#print axioms actualPalmProbabilityIntegralAbsFromSquare
#print axioms actualPalmMarkedCorrectedBracketScalingL1
end
end ASEPTwoPin
