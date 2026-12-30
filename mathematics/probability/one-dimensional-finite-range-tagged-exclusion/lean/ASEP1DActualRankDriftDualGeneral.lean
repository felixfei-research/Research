import ASEP1DActualRankDriftDual
import ASEP1DActualRankFluxDualBoundGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankDrift_energyDual_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L N:ℤ) (hL:0≤L) (hN:0≤N) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (hSupport:orderPhysicalSupport N F):
    δ*(∫η,rankDrift S p η*F η ∂palmMeasure ρ hρ hρ1)^2≤
      (actualRankFluxBound S p 0)^2*generalRankCost S p δ L*markedFiniteEnergy ρ hρ hρ1 S p (N+L) F:=by
  rw [rankDrift_fluxPairing ρ hρ hρ1 S p hS0 F hF C hC]
  have H:=actualRankFlux_dualBound_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L hL hZ (fun _=>0) measurable_const 0 (by simp) F hF C hC
  let T:=generalRankRadius S p δ L
  have H1:markedFiniteEnergy ρ hρ hρ1 S p T F≤markedFiniteEnergy ρ hρ hρ1 S p (N+L) F:=by
    by_cases h:T≤N+L
    · exact markedFiniteEnergy_mono ρ hρ hρ1 S p hp T (N+L) h F
    · exact (markedCylinderEnergy_stable ρ hρ hρ1 S p hS0 N L (N+L) T hN hZ le_rfl (by omega) F hSupport).symm.le
  apply H.trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_left H1 (mul_nonneg (sq_nonneg _) (generalRankCost_nonneg S p δ _))
#print axioms rankDrift_energyDual_general
end
end ASEP1D
