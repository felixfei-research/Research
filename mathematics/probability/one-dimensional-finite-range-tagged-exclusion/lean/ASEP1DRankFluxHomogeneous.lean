import ASEP1DRankFluxAffine
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem markedFiniteEnergy_scale (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (R:ℤ)
    (F:(ℤ→Bool)→ℝ) (a:ℝ):
    markedFiniteEnergy ρ hρ hρ1 S p R (fun x=>a*F x)=a^2*markedFiniteEnergy ρ hρ hρ1 S p R F:=by
  unfold markedFiniteEnergy markedArrowCost
  simp_rw [←mul_sub,mul_pow,integral_const_mul,←Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring
theorem actualRankFlux_square_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    Integrable (fun η=>(actualRankFlux S p F η)^2) (palmMeasure ρ hρ hρ1):=by
  apply boundedMeasurable_integrable ρ hρ hρ1 _ ((actualRankFlux_measurable S p F hF).pow_const 2) ((actualRankFluxBound S p C)^2)
  intro η
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (actualRankFlux_bound S p F C hC η) 2
theorem actualRankFlux_difference_square_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ)
    (F G:(ℤ→Bool)→ℝ) (hF:Measurable F) (hG:Measurable G) (C D:ℝ) (hC:∀η,|F η|≤C) (hD:∀η,|G η|≤D):
    Integrable (fun η=>(actualRankFlux S p F η-actualRankFlux S p G η)^2) (palmMeasure ρ hρ hρ1):=by
  apply boundedMeasurable_integrable ρ hρ hρ1 _ (((actualRankFlux_measurable S p F hF).sub (actualRankFlux_measurable S p G hG)).pow_const 2)
    ((actualRankFluxBound S p C+actualRankFluxBound S p D)^2)
  intro η
  rw [abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (actualRankFlux_bound S p F C hC η) (actualRankFlux_bound S p G D hD η))) 2
#print axioms markedFiniteEnergy_scale
#print axioms actualRankFlux_square_integrable
#print axioms actualRankFlux_difference_square_integrable
end
end ASEP1D
