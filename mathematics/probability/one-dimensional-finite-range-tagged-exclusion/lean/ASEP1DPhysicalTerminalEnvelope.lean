import ASEP1DHeightTerminalEnvelopeL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem physicalTerminalEnvelope_AE (S:Finset ℤ) (hS:0∉S) (hSym:∀z:ℤ,z∈S↔ -z∈S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal):
    ∀ᵐω∂pathLaw S ρ hρ hρ1 p hp,
      |actualPhysicalCentered S ρ p ω t|≤
        (4/3)*(|(actualOrderRank S ω t:ℝ)|+|actualCenteredHeight S ρ p ω ⌊taggedVelocity S ρ p*t⌋ t|+
        heightTerminalEnvelope ρ ⌊taggedVelocity S ρ p*t⌋ (actualLabOccupation S ω t)+ρ/4):=by
  let v:=taggedVelocity S ρ p
  let y:ℤ:=⌊v*t⌋
  filter_upwards [heightTerminalEnvelope_spatialAE S hS hSym ρ hρ hρ1 p hp hpos t y,actualCenteredRankHeightAE S hS ρ hρ hρ1 p hp] with ω hSpatial hRank
  have hY:|v*(t:ℝ)-(y:ℝ)|≤1:=by
    have h1:=Int.floor_le (v*(t:ℝ))
    have h2:=Int.lt_floor_add_one (v*(t:ℝ))
    change |v*(t:ℝ)-((⌊v*(t:ℝ)⌋:ℤ):ℝ)|≤1
    rw [abs_le]
    constructor <;> linarith
  have hDist:|((tagPosition S ω t:ℝ)-(y:ℝ))|≤|(tagPosition S ω t:ℝ)-v*t|+1:=by
    have H:=abs_sub_le (tagPosition S ω t:ℝ) (v*(t:ℝ)) (y:ℝ)
    exact H.trans (add_le_add_left hY _)
  have hRank0:actualPhysicalCentered S ρ p ω t=(actualOrderRank S ω t:ℝ)+actualCenteredHeight S ρ p ω (tagPosition S ω t) t:=hRank t
  have H:=hSpatial (tagPosition S ω t)
  have H1:=abs_sub_le (actualCenteredHeight S ρ p ω (tagPosition S ω t) t) (actualCenteredHeight S ρ p ω y t) 0
  simp only [sub_zero] at H1
  have H2:=abs_add_le (actualOrderRank S ω t:ℝ) (actualCenteredHeight S ρ p ω (tagPosition S ω t) t)
  rw [←hRank0] at H2
  have hP:|actualPhysicalCentered S ρ p ω t|=ρ*|(tagPosition S ω t:ℝ)-v*t|:=by unfold actualPhysicalCentered;rw [abs_mul,abs_of_pos hρ]
  have hDist':ρ/4*|((tagPosition S ω t:ℝ)-(y:ℝ))|≤|actualPhysicalCentered S ρ p ω t|/4+ρ/4:=by
    rw [hP]
    linarith [mul_le_mul_of_nonneg_left hDist (show 0≤ρ/4 by positivity)]
  change |actualPhysicalCentered S ρ p ω t|≤(4/3)*(|(actualOrderRank S ω t:ℝ)|+|actualCenteredHeight S ρ p ω y t|+heightTerminalEnvelope ρ y (actualLabOccupation S ω t)+ρ/4)
  linarith
#print axioms physicalTerminalEnvelope_AE
end
end ASEP1D
