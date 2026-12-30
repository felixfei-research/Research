import ASEP1DHeightBoxPhysicalDrift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
def heightBoxDriftSupport (S V:Finset ℤ):Finset ℤ:=
  (labCurrentSupport S V∪V)∪S.biUnion (fun z=>V.map (heightShiftEmbedding (-z)))
theorem heightBoxDriftSupport_bound (S V:Finset ℤ):
    V⊆heightBoxDriftSupport S V ∧ labCurrentSupport S V⊆heightBoxDriftSupport S V ∧
      ∀z∈S,V⊆(heightBoxDriftSupport S V).map (heightShiftEmbedding z) := by
  refine ⟨Finset.subset_union_right.trans Finset.subset_union_left,
    Finset.subset_union_left.trans Finset.subset_union_left,?_⟩
  intro z hz k hk
  apply Finset.mem_map.mpr
  refine ⟨k-z,?_ ,?_⟩
  · apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨z,hz,Finset.mem_map.mpr ⟨k,hk,?_⟩⟩
    change k+(-z)=k-z
    ring
  · change k-z+z=k
    ring
theorem heightBox_physicalCharacteristicDriftError_unconditional (S V:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (N:ℕ) (hN:0<N)
    (y ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (η:ℤ→Bool)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V):
    |labFieldRate S (labCurrentSupport S V) p (labCurrentField S V (heightBoxWeight N y)) η-
      ρ*(1-ρ)*meanJump S p-heightCharacteristic S ρ p*(∑u∈V,heightBoxDerivativeWeight N y u*labCenteredOcc ρ η u)+
      labAlignedQuadraticFlux V S p (heightBoxWeight N y) ρ η|≤
      2*((1+ρ)*heightKernelSecondMoment S p+|heightCharacteristic S ρ p|)/N:=
  heightBox_physicalCharacteristicDriftError S V (heightBoxDriftSupport S V) p hp N hN y ρ hρ hρ1 η
    (heightBoxDriftSupport_bound S V).1 (heightBoxDriftSupport_bound S V).2.1 hV
    (fun z hz=>hV.trans ((heightBoxDriftSupport_bound S V).2.2 z hz))
#print axioms heightBox_physicalCharacteristicDriftError_unconditional
end
end ASEP1D
