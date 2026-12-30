import ASEP1DRankCorrectionZeroEnergy
import ASEP1DActualRankDriftDualGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem gatedRankCorrection_zero_energy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (L:ℤ) (hL:0≤L) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (u z:ℤ) (hz:z≠0) (hZ:|z|≤L):
    δ*(∫η,(gatedPhysicalRankCorrection η u z F 0)^2 ∂palmMeasure ρ hρ hρ1)≤
      2*δ*(localRankJumpBound u z)^2+
      2*((orderShiftRange z).card:ℝ)^2*(L:ℝ)^2*(generalRankCost S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (generalRankRadius S p δ L) F):=by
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
  have H2:=markedRestore_globalEnergy_general ρ hρ hρ1 S p hp δ hδ hControl L hL F hF C hC u z hz hZ
  apply (mul_le_mul_of_nonneg_left H hδ.le).trans
  change δ*(2*B^2+2*(∫η,G η ∂μ))≤_
  change δ*(∫η,G η ∂μ)≤_ at H2
  linarith
#print axioms gatedRankCorrection_zero_energy_general
end
end ASEP1D
