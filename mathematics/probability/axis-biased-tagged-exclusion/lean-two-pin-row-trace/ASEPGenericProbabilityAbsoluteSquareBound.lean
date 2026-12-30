import ASEPGenericCharacteristicPhaseDistance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericProbabilityAbsoluteSquareBound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X:Ω→ℝ) (hX:MemLp X 2 μ) (e:ℝ) (he:0<e) (hSq:(∫a,(X a)^2 ∂μ)≤e^2):
    (∫a,|X a| ∂μ)≤e:=by
  have hI:Integrable (fun a=>|X a|) μ:=(hX.integrable (by norm_num)).abs
  have hI2:Integrable (fun a=>(X a)^2) μ:=(memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  have H:(∫a,2*e*|X a| ∂μ)≤∫a,e^2+(X a)^2 ∂μ:=integral_mono (hI.const_mul _) ((integrable_const _).add hI2) fun a=>by
    have H:=sq_nonneg (|X a|-e)
    rw [show (|X a|-e)^2=|X a|^2-2*e*|X a|+e^2 by ring,sq_abs] at H
    linarith
  rw [integral_const_mul,integral_add (integrable_const _) hI2,integral_const,measureReal_univ_eq_one,one_smul] at H
  nlinarith

#print axioms asepGenericProbabilityAbsoluteSquareBound
end
end ASEPTwoPin
