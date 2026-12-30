import ASEP1DActualRankFluxSupportPairing
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem boundedMeasurable_integrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    Integrable F (palmMeasure ρ hρ hρ1):=by
  apply Integrable.of_bound hF.stronglyMeasurable.aestronglyMeasurable C
  exact Eventually.of_forall fun η=>by rw [Real.norm_eq_abs];exact hC η
theorem actualRankFlux_dualBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (G:(ℤ→Bool)→ℝ) (hG:Measurable G) (B:ℝ) (hB:∀η,|G η|≤B)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C):
    δ*(∫η,actualRankFlux S p G η*(F η-F (orderReroot η 1)) ∂palmMeasure ρ hρ hρ1)^2≤
      (actualRankFluxBound S p B)^2*(localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F):=by
  let μ:=palmMeasure ρ hρ hρ1
  let J:=actualRankFlux S p G
  let K:=actualRankFluxBound S p B
  let Δ:=fun η=>F η-F (orderReroot η 1)
  let A:=anchorVacancySet L
  haveI:IsProbabilityMeasure μ:=by unfold μ;infer_instance
  have hJ:=actualRankFlux_measurable S p G hG
  have hΔ:Measurable Δ:=hF.sub (hF.comp (orderReroot_variable_measurable id _ measurable_id measurable_const))
  have hK:∀η,|J η|≤K:=actualRankFlux_bound S p G B hB
  have hD:∀η,|Δ η|≤2*C:=fun η=>(abs_sub _ _).trans (by linarith [hC η,hC (orderReroot η 1)])
  have hC0:0≤C:=(abs_nonneg _).trans (hC (fun _=>false))
  have hK0:0≤K:=(abs_nonneg _).trans (hK (fun _=>false))
  have hM:∀η,|J η*Δ η|≤K*(2*C):=by
    intro η;rw [abs_mul];exact mul_le_mul (hK η) (hD η) (abs_nonneg _) hK0
  have hI:=boundedMeasurable_integrable ρ hρ hρ1 (fun η=>J η*Δ η) (hJ.mul hΔ) _ hM
  have hI2:=boundedMeasurable_integrable ρ hρ hρ1 (fun η=>(J η*Δ η)^2) ((hJ.mul hΔ).pow_const 2) ((K*(2*C))^2)
    (fun η=>by rw [abs_of_nonneg (sq_nonneg _)];simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM η) 2)
  have H:=probability_integral_square_bound μ _ hI hI2
  have hAux:Integrable (adjacentAnchorCost F) μ:=boundedMeasurable_integrable ρ hρ hρ1 _ (adjacentAnchorCost_measurable F hF) ((2*C)^2)
    (fun η=>by rw [abs_of_nonneg (adjacentAnchorCost_bound F C hC η).1];exact (adjacentAnchorCost_bound F C hC η).2)
  have H2:(∫η,(J η*Δ η)^2 ∂μ)≤K^2*(∫η in A,adjacentAnchorCost F η ∂μ):=by
    rw [←integral_indicator (anchorVacancySet_measurable L),←integral_const_mul]
    apply integral_mono_ae hI2 ((hAux.indicator (anchorVacancySet_measurable L)).const_mul _)
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    change (J η*Δ η)^2≤K^2*A.indicator (adjacentAnchorCost F) η
    by_cases hη:η∈A
    · rw [Set.indicator_of_mem hη,mul_pow]
      have HJ:J η^2≤K^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hK η) 2
      have HD:Δ η^2=adjacentAnchorCost F η:=by unfold Δ adjacentAnchorCost;ring
      rw [HD]
      exact mul_le_mul_of_nonneg_right HJ (adjacentAnchorCost_bound F C hC η).1
    · have HJ:J η=0:=by by_contra! H;exact hη (actualRankFlux_nonzero_vacancy S p hS0 L hL hZ η ⟨hr,hl⟩ G H)
      rw [HJ,zero_mul,zero_pow (by norm_num),Set.indicator_of_notMem hη,mul_zero]
  apply (mul_le_mul_of_nonneg_left (H.trans H2) hδ.le).trans
  rw [←mul_assoc,mul_comm δ _,mul_assoc]
  exact mul_le_mul_of_nonneg_left (localAnchorVacancy_energy ρ hρ hρ1 S p hp δ hδ hS hP L hL F hF C hC) (sq_nonneg _)
#print axioms boundedMeasurable_integrable
#print axioms actualRankFlux_dualBound
end
end ASEP1D
