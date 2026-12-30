import ASEP1DRankFluxGraphEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem actualRankFlux_memLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (F:LineCylinderSpace):
    MemLp (actualRankFlux S p F.1) 2 (palmMeasure ρ hρ hρ1):=by
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  exact MemLp.of_bound (actualRankFlux_measurable S p F.1 hM).stronglyMeasurable.aestronglyMeasurable _ (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs];exact actualRankFlux_bound S p F.1 C hC η)
def actualRankFluxToLp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (F:LineCylinderSpace):LineL2 ρ hρ hρ1:=
  MemLp.toLp _ (actualRankFlux_memLp ρ hρ hρ1 S p F)
theorem actualRankFluxToLp_difference_norm (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (F G:LineCylinderSpace):
    ‖actualRankFluxToLp ρ hρ hρ1 S p F-actualRankFluxToLp ρ hρ hρ1 S p G‖^2=
      ∫η,(actualRankFlux S p F.1 η-actualRankFlux S p G.1 η)^2 ∂palmMeasure ρ hρ hρ1:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (actualRankFluxToLp ρ hρ hρ1 S p F) (actualRankFluxToLp ρ hρ hρ1 S p G),
    MemLp.coeFn_toLp (actualRankFlux_memLp ρ hρ hρ1 S p F),MemLp.coeFn_toLp (actualRankFlux_memLp ρ hρ hρ1 S p G)] with η h1 h2 h3
  change inner ℝ ((actualRankFluxToLp ρ hρ hρ1 S p F-actualRankFluxToLp ρ hρ hρ1 S p G) η) ((actualRankFluxToLp ρ hρ hρ1 S p F-actualRankFluxToLp ρ hρ hρ1 S p G) η)=_
  rw [h1]
  change inner ℝ ((actualRankFluxToLp ρ hρ hρ1 S p F) η-(actualRankFluxToLp ρ hρ hρ1 S p G) η) ((actualRankFluxToLp ρ hρ hρ1 S p F) η-(actualRankFluxToLp ρ hρ hρ1 S p G) η)=_
  unfold actualRankFluxToLp
  rw [h2,h3]
  simp [pow_two]
theorem actualRankFluxToLp_difference_graphEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (F G:LineCylinderSpace):
    δ*‖actualRankFluxToLp ρ hρ hρ1 S p F-actualRankFluxToLp ρ hρ hρ1 S p G‖^2≤
      2*rankFluxConstantB S p L*(-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 (F-G)) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L hL hZ (F-G)))):=by
  rw [actualRankFluxToLp_difference_norm]
  exact actualRankFlux_difference_graphEnergy ρ hρ hρ1 S p hp δ hδ hS hP hS0 L hL hZ hpos F G
#print axioms actualRankFlux_memLp
#print axioms actualRankFluxToLp_difference_norm
#print axioms actualRankFluxToLp_difference_graphEnergy
end
end ASEP1D
