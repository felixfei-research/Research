import ASEP1DHeightBoxDrift
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem heightBox_fieldRate_eq (S V D:Finset ℤ) (p:ℤ→ℝ) (w:ℤ→ℝ) (η:ℤ→Bool):
    labFieldRate S D p (labCurrentField S V w) η=labWeightedFlux D S p (labCutArrowCoefficient V w) η:=by
  unfold labFieldRate labWeightedFlux
  rw [Finset.sum_coe_sort (embeddedSupport S) (fun i:Site=>∑u∈D,p i.1*labCurrentField S V w u i.1*labArrowGateReal η u i.1),embeddedSupport,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro z hz
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp [lineEmbedding,lineSite,labCurrentField,hz,mul_assoc]
theorem heightBox_fieldAlignmentError (S V D:Finset ℤ) (p:ℤ→ℝ) (hp:∀ z,0≤p z)
    (N:ℕ) (hN:0<N) (y:ℝ) (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V) (η:ℤ→Bool):
    |labFieldRate S D p (labCurrentField S V (heightBoxWeight N y)) η-
      labWeightedFlux D S p (fun u z=>(z:ℝ)*heightBoxWeight N y u) η|≤2*heightKernelSecondMoment S p/N:=by
  rw [heightBox_fieldRate_eq]
  apply (labWeightedFlux_alignment D S p hp _ _ η).trans
  unfold heightKernelSecondMoment
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_le_sum
  intro z hz
  have h:=mul_le_mul_of_nonneg_left (heightArrow_boxAlignment N hN y V D hV z) (hp z)
  convert h using 1 <;> ring
theorem heightBox_characteristicDriftError (S V D:Finset ℤ) (p:ℤ→ℝ) (hp:∀ z,0≤p z)
    (N:ℕ) (hN:0<N) (y:ℝ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (η:ℤ→Bool)
    (hV:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆V)
    (hD:Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆D)
    (hD':∀z∈S,Finset.Icc ⌊y⌋ (⌊y⌋+(N:ℤ))⊆D.map (heightShiftEmbedding z)):
    |labFieldRate S D p (labCurrentField S V (heightBoxWeight N y)) η-
      ρ*(1-ρ)*meanJump S p-heightCharacteristic S ρ p*(∑u∈D,heightBoxDerivativeWeight N y u*labCenteredOcc ρ η u)+
      labAlignedQuadraticFlux D S p (heightBoxWeight N y) ρ η|≤
      2*((1+ρ)*heightKernelSecondMoment S p+|heightCharacteristic S ρ p|)/N:=by
  let w:=heightBoxWeight N y
  let L:=∑u∈D,w u*labCenteredOcc ρ η u
  let L':=∑u∈D,heightBoxDerivativeWeight N y u*labCenteredOcc ρ η u
  let R:=∑z∈S,p z*(z:ℝ)*(∑u∈D,w u*labCenteredOcc ρ η (u+z))
  let A:=labWeightedFlux D S p (fun u z=>(z:ℝ)*w u) η
  let F:=labFieldRate S D p (labCurrentField S V w) η
  let Q:=labAlignedQuadraticFlux D S p w ρ η
  let c:=heightCharacteristic S ρ p
  let m:=meanJump S p
  change |F-ρ*(1-ρ)*m-c*L'+Q|≤_
  have hA:A=ρ*(1-ρ)*m+(1-ρ)*m*L-ρ*R-Q:=by
    unfold A
    rw [labAlignedFlux_expand,heightBoxWeight_mass N hN y D hD,mul_one]
  have he:F-ρ*(1-ρ)*m-c*L'+Q=(F-A)-ρ*(R-m*L)+c*(L-L'):=by
    rw [hA]
    unfold c heightCharacteristic m
    ring
  rw [he]
  have H1:=heightBox_fieldAlignmentError S V D p hp N hN y hV η
  have H2:=heightBox_alignedLinearError N hN y D S p hp ρ hρ hρ1 η hD hD'
  have H3:=heightBox_weightedDerivative N hN y D (labCenteredOcc ρ η) (labCenteredOcc_bound ρ hρ hρ1 η)
  change |F-A|≤_ at H1
  change |R-m*L|≤_ at H2
  change |L-L'|≤_ at H3
  calc
    _ ≤ |F-A|+|ρ*(R-m*L)|+|c*(L-L')|:=(abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    _ ≤ 2*heightKernelSecondMoment S p/N+ρ*(2*heightKernelSecondMoment S p/N)+|c| * (2/N):=by
      rw [abs_mul,abs_mul,abs_of_nonneg hρ.le]
      exact add_le_add (add_le_add H1 (mul_le_mul_of_nonneg_left H2 hρ.le)) (mul_le_mul_of_nonneg_left H3 (abs_nonneg _))
    _ = _:=by ring
#print axioms heightBox_fieldRate_eq
#print axioms heightBox_fieldAlignmentError
#print axioms heightBox_characteristicDriftError
end
end ASEP1D
