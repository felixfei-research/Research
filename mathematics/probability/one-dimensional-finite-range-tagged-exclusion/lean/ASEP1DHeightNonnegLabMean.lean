import ASEP1DHeightLabVariationMean
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem particleLab_nonnegMeanBound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,0≤F η∧F η≤C):
    ρ*(∫a,F (actualLabOccupation S a t)∂pathLaw S ρ hρ hρ1 p hp)≤∫η,F η∂palmMeasure ρ hρ hρ1:=by
  have H:=particleLab_stationarySqBound S hS hSym ρ hρ hρ1 p hp hpos t
    (fun η=>Real.sqrt (F η)) (Real.continuous_sqrt.measurable.comp hF) (Real.sqrt C)
    (fun η=>by rw [abs_of_nonneg (Real.sqrt_nonneg _)];exact Real.sqrt_le_sqrt (hC η).2)
  simpa only [Real.sq_sqrt (hC _).1] using H
theorem particleLab_nonnegIntegratedMeanBound (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (T:NNReal) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,0≤F η∧F η≤C):
    ρ*(∫a,(∫v in 0..(T:ℝ),F (actualLabOccupation S a v.toNNReal))∂pathLaw S ρ hρ hρ1 p hp)≤
      (T:ℝ)*(∫η,F η∂palmMeasure ρ hρ hρ1):=by
  let G:=fun (v:ℝ) (η:ℤ→Bool)=>Real.sqrt (F η)
  have hG:Measurable (Function.uncurry G):=(Real.continuous_sqrt.measurable.comp hF).comp measurable_snd
  have H:=particleLab_movingSqBound S hS hSym ρ hρ hρ1 p hp hpos T G hG (Real.sqrt C) (∫η,F η∂palmMeasure ρ hρ hρ1)
    (fun v η=>by unfold G;rw [abs_of_nonneg (Real.sqrt_nonneg _)];exact Real.sqrt_le_sqrt (hC η).2)
    (fun v=>by unfold G;simp_rw [Real.sq_sqrt (hC _).1];exact le_rfl)
  have he:∀v η,(G v η)^2=F η:=fun v η=>Real.sq_sqrt (hC η).1
  simpa only [he] using H
#print axioms particleLab_nonnegMeanBound
#print axioms particleLab_nonnegIntegratedMeanBound
end
end ASEP1D
