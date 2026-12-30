import ASEP1DHeightBoxPathIdentity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem heightBox_fieldRate_enlarge (S V D:Finset ℤ) (hD:labCurrentSupport S V⊆D)
    (p:ℤ→ℝ) (w:ℤ→ℝ) (η:ℤ→Bool):
    labFieldRate S (labCurrentSupport S V) p (labCurrentField S V w) η=
      labFieldRate S D p (labCurrentField S V w) η:=by
  unfold labFieldRate
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_subset hD
  intro u hu hn
  rw [labCurrentField_support S V w u hn,mul_zero,zero_mul]
theorem heightBox_derivativeWeight_support (N:ℕ) (y:ℝ) (V:Finset ℤ) (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V)
    (k:ℤ) (hk:k∉V):heightBoxDerivativeWeight N y k=0:=by
  unfold heightBoxDerivativeWeight
  apply if_neg
  intro h
  exact hk (hV (Finset.mem_Icc.mpr ⟨h.1.le,h.2⟩))
theorem heightBox_derivativeSum_enlarge (N:ℕ) (y:ℝ) (V D:Finset ℤ) (hVD:V⊆D)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (f:ℤ→ℝ):
    ∑k∈V,heightBoxDerivativeWeight N y k*f k=∑k∈D,heightBoxDerivativeWeight N y k*f k:=by
  apply Finset.sum_subset hVD
  intro k hk hn
  rw [heightBox_derivativeWeight_support N y V hV k hn,zero_mul]
theorem heightBox_quadraticFlux_enlarge (S V D:Finset ℤ) (hVD:V⊆D) (N:ℕ) (y ρ:ℝ)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (p:ℤ→ℝ) (η:ℤ→Bool):
    labAlignedQuadraticFlux V S p (heightBoxWeight N y) ρ η=labAlignedQuadraticFlux D S p (heightBoxWeight N y) ρ η:=by
  unfold labAlignedQuadraticFlux
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply Finset.sum_subset hVD
  intro k hk hn
  rw [heightBoxWeight_support N y k (fun hh=>hn (hV hh)),zero_mul,zero_mul]
theorem heightBox_physicalCharacteristicDriftError (S V D:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (N:ℕ) (hN:0<N)
    (y ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (η:ℤ→Bool) (hVD:V⊆D) (hSD:labCurrentSupport S V⊆D)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V)
    (hD':∀z∈S,Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆D.map (heightShiftEmbedding z)):
    |labFieldRate S (labCurrentSupport S V) p (labCurrentField S V (heightBoxWeight N y)) η-
      ρ*(1-ρ)*meanJump S p-heightCharacteristic S ρ p*(∑u∈V,heightBoxDerivativeWeight N y u*labCenteredOcc ρ η u)+
      labAlignedQuadraticFlux V S p (heightBoxWeight N y) ρ η|≤
      2*((1+ρ)*heightKernelSecondMoment S p+|heightCharacteristic S ρ p|)/N:=by
  rw [heightBox_fieldRate_enlarge S V D hSD,heightBox_derivativeSum_enlarge N y V D hVD hV,
    heightBox_quadraticFlux_enlarge S V D hVD N y ρ hV]
  exact heightBox_characteristicDriftError S V D p hp N hN y ρ hρ hρ1 η hV (hV.trans hVD) hD'
#print axioms heightBox_physicalCharacteristicDriftError
end
end ASEP1D
