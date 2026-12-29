import ASEPActualDegreeOneResidualFullCloudTests
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 2000000

theorem actualPalmTaggedFullPhysicalResidualUnitCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity p i≠0)
    (ε:ℝ) (hε:0<ε):
    ∀ᶠ lm:ℝ×ℝ in (nhdsWithin 0 (Ioi 0)) ×ˢ (nhdsWithin 0 (Ioi 0)),
      ∀g:GlobalCloudL2,complexExchangeEnergy 1 g≤1→complexExchangeEnergy 2 g≤1→
      ‖inner ℂ g (actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k)‖<ε:=by
  have hhalf:0<ENNReal.ofReal (ε/2):=ENNReal.ofReal_pos.mpr (by linarith)
  have hF:=actualPalmTaggedTrueSingletonResidualUnitCauchy ρ hρ hρ1 p hp hpos k hv (ENNReal.ofReal (ε/2)) hhalf
  have hS:=actualPalmTaggedTrueRaisingResidualUnitCauchy ρ hρ hρ1 p hp hpos k hv (ENNReal.ofReal (ε/2)) hhalf
  filter_upwards [hF,hS] with lm hF hS
  intro g hE1 hE2
  let r:=actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k
  have hr:actualDegreeAtMost 2 r:=by
    intro B hB
    change actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k B-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k B=0
    rw [actualPalmTaggedResidualDegree ρ hρ hρ1 p hp hpos lm.1 k B hB,
      actualPalmTaggedResidualDegree ρ hρ hρ1 p hp hpos lm.2 k B hB,sub_self]
  have hz:r ∅=0:=by
    change actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.1 k ∅-
        actualPalmTaggedCorrectorResidual ρ hρ hρ1 p hp hpos lm.2 k ∅=0
    rw [actualPalmResidualEmptyZero,actualPalmResidualEmptyZero,sub_self]
  let w:=actualDegreeOneExtractSeq g
  have hw:complexExchangeEnergy 1 (actualDegreeOneCloudCoeff w)≤1:=by
    change complexExchangeEnergy 1 (actualDegreeOneCloudLp w)≤1
    rw [actualDegreeOneExtractExact,actualCloudDegreeLpRestrictionEnergy]
    exact hE1
  have h1:=hF w hw
  rw [actualDegreeOneExtractExact] at h1
  have h2:=hS (actualCloudDegreeLpRestriction g 2) (fun B hB=>by
    change actualCloudDegreeRestriction g 2 B=0
    simp [actualCloudDegreeRestriction,hB]) (by rwa [actualCloudDegreeLpRestrictionEnergy])
  change ‖inner ℂ g r‖<ε
  rw [actualDegreeTwoCenteredPairSplit g r hr hz]
  have h1':‖inner ℂ (actualCloudDegreeLpRestriction g 1) r‖<ε/2:=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith:0<ε/2)).mp h1
  have h2':‖inner ℂ (actualCloudDegreeLpRestriction g 2) r‖<ε/2:=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith:0<ε/2)).mp h2
  exact (norm_add_le _ _).trans_lt (by linarith)

#print axioms actualPalmTaggedFullPhysicalResidualUnitCauchy
end
end ASEPTwoPin
