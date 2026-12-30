import ASEP1DGatedRankCorrectionEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem markedRankLocal_bound (η:ℤ→Bool) (u z:ℤ):|markedRankLocal η u z|≤localRankJumpBound u z:=by
  unfold markedRankLocal
  split_ifs with H
  · have H:=physicalRankJump_bound η u z 0
    unfold physicalLabelRank at H
    simpa [orderPosition_zero] using H
  · rw [abs_zero];exact localRankJumpBound_nonneg u z
theorem markedRankLocal_measurable (u z:ℤ):Measurable (fun η=>markedRankLocal η u z):=by
  unfold markedRankLocal
  exact Measurable.ite (orderArrowGate_measurable u z) ((measurable_of_countable (fun x:ℤ=>(x:ℝ))).comp (physicalRankArrow_measurable u z)) measurable_const
theorem gatedRankCorrection_zero_energy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (L:ℤ) (hL:0≤L) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (u z:ℤ) (hz:z≠0) (hZ:|z|≤L):
    δ*(∫η,(gatedPhysicalRankCorrection η u z F 0)^2 ∂palmMeasure ρ hρ hρ1)≤
      2*δ*(localRankJumpBound u z)^2+
      2*((orderShiftRange z).card:ℝ)^2*(L:ℝ)^2*(localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F):=by
  let μ:=palmMeasure ρ hρ hρ1
  let B:=localRankJumpBound u z
  let G:=fun η=>(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2
  haveI:IsProbabilityMeasure μ:=by unfold μ;infer_instance
  have hG:Integrable G μ:=boundedDifference_square_integrable ρ hρ hρ1 F hF C hC _ _ (markedArrowUpdate_measurable u z) (orderArrowUpdate_measurable u z)
  have H:(∫η,(gatedPhysicalRankCorrection η u z F 0)^2 ∂μ)≤2*B^2+2*(∫η,G η ∂μ):=by
    have hI:Integrable (fun _ :ℤ→Bool=>2*B^2) μ:=integrable_const _
    rw [←integral_const_mul,←show (∫_ :ℤ→Bool,2*B^2 ∂μ)=2*B^2 by simp,←integral_add hI (hG.const_mul _)]
    apply integral_mono_ae (gatedPhysicalRankCorrection_sq_integrable ρ hρ hρ1 u z 0 F hF C hC) (hI.add (hG.const_mul _))
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    change (gatedPhysicalRankCorrection η u z F 0)^2≤2*B^2+2*G η
    rw [gatedPhysicalRankCorrection_zero_eq η ⟨hr,hl⟩ u z hz F]
    have hB:(markedRankLocal η u z)^2≤B^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (markedRankLocal_bound η u z) 2
    unfold G
    nlinarith [sq_nonneg (markedRankLocal η u z-(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z)))]
  have H2:=markedRestore_globalEnergy ρ hρ hρ1 S p hp δ hδ hS hP L hL F hF C hC u z hz hZ
  apply (mul_le_mul_of_nonneg_left H hδ.le).trans
  change δ*(2*B^2+2*(∫η,G η ∂μ))≤_
  change δ*(∫η,G η ∂μ)≤_ at H2
  linarith
#print axioms markedRankLocal_bound
#print axioms markedRankLocal_measurable
#print axioms gatedRankCorrection_zero_energy
end
end ASEP1D
