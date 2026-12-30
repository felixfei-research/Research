import ASEP1DLocalCrossedAnchorEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem actualCrossedPair_preEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (L:ℤ) (hL:0≤L) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (u z d j:ℤ) (hz:|z|≤L) (E:Set (ℤ→Bool)) (hE:MeasurableSet E)
    (hBranch:E⊆orderArrowBranch u z d)
    (hPos:∀η∈E,min u (u+z)≤orderPosition η j∧orderPosition η (j+1)≤max u (u+z)):
    δ*(∫η in E,adjacentAnchorCost F (orderReroot η j) ∂palmMeasure ρ hρ hρ1)≤
      localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F:=by
  have hT:Measurable (fun η:ℤ→Bool=>orderReroot η j):=orderReroot_variable_measurable id (fun _=>j) measurable_id measurable_const
  apply localAnchorVacancy_pullbackEnergy ρ hρ hρ1 S p hp δ hδ hS hP L hL F hF C hC E hE _ hT (reroot_restrict_map_le ρ hρ hρ1 j E)
  intro η hη
  obtain ⟨hI,hu,hv,hd⟩:=hBranch hη
  obtain ⟨ha,hb⟩:=hPos η hη
  have hZZ:=abs_le.mp hz
  have hlen:max u (u+z)-min u (u+z)≤L:=by omega
  exact reroot_crossedAnchor_mem η hI _ _ (u+z) j L hlen ⟨min_le_right _ _,le_max_right _ _⟩ hv ha hb
theorem actualCrossedPair_postEnergy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z)
    (L:ℤ) (hL:0≤L) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (u z d j:ℤ) (hz:|z|≤L) (E:Set (ℤ→Bool)) (hE:MeasurableSet E)
    (hBranch:E⊆orderArrowBranch u z d)
    (hPos:∀η∈E,min u (u+z)-d≤orderPosition (orderArrowUpdate η u z) j∧orderPosition (orderArrowUpdate η u z) (j+1)≤max u (u+z)-d):
    δ*(∫η in E,adjacentAnchorCost F (orderReroot (orderArrowUpdate η u z) j) ∂palmMeasure ρ hρ hρ1)≤
      localAnchorRateConstant L (2*L.natAbs+1)*markedFiniteEnergy ρ hρ hρ1 S p (L+4*((2*L.natAbs+1:ℕ):ℤ)+2) F:=by
  let T:=fun η:ℤ→Bool=>orderReroot (orderArrowUpdate η u z) j
  have hT:Measurable T:=orderReroot_variable_measurable _ (fun _=>j) (orderArrowUpdate_measurable u z) measurable_const
  apply localAnchorVacancy_pullbackEnergy ρ hρ hρ1 S p hp δ hδ hS hP L hL F hF C hC E hE T hT (orderArrowReroot_branch_map_le ρ hρ hρ1 u z d j E hBranch)
  intro η hη
  let θ:=orderArrowUpdate η u z
  obtain ⟨hI,hu,hv,hd⟩:=orderArrowBranch_update_mem u z d η (hBranch hη)
  change labTwoSided θ at hI
  have hv':palmOccupation θ (u-d)=false:=by simpa [show u+z-d+ -z=u-d by omega] using hv
  obtain ⟨ha,hb⟩:=hPos η hη
  have hZZ:=abs_le.mp hz
  have hlen:max u (u+z)-d-(min u (u+z)-d)≤L:=by omega
  change orderReroot θ j∈anchorVacancySet L
  exact reroot_crossedAnchor_mem θ hI _ _ (u-d) j L hlen ⟨by omega,by omega⟩ hv' ha hb
#print axioms actualCrossedPair_preEnergy
#print axioms actualCrossedPair_postEnergy
end
end ASEP1D
