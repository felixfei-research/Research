import ASEP1DMarkedArrowWordIntegral
import ASEP1DLocalGapAnchorSwap
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem localArrowAlphabet_rateDomination (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (δ:ℝ) (hδ:0≤δ) (U:ℤ) (F:(ℤ→Bool)→ℝ)
    (hS:({-2,-1,1,2}:Finset ℤ)⊆S) (hP:∀z∈({-2,-1,1,2}:Finset ℤ),δ≤p z):
    δ*(∑e∈localArrowAlphabet U,∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1)≤
      markedFiniteEnergy ρ hρ hρ1 S p U F:=by
  unfold localArrowAlphabet markedFiniteEnergy
  rw [Finset.sum_product]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  rw [Finset.mul_sum]
  calc
    _≤∑z∈({-2,-1,1,2}:Finset ℤ),p z*(∑u∈Finset.Icc (-U) U,∫η,markedArrowCost u z F η ∂palmMeasure ρ hρ hρ1):=by
      apply Finset.sum_le_sum
      intro z hz
      exact mul_le_mul_of_nonneg_right (hP z hz) (Finset.sum_nonneg fun u hu=>markedArrowCost_integral_nonneg ρ hρ hρ1 u z F)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hS (fun z hz hnot=>mul_nonneg (hp z) (Finset.sum_nonneg fun u hu=>markedArrowCost_integral_nonneg ρ hρ hρ1 u z F))
theorem localAnchorEnergy_comparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (R:ℤ) (hR:0≤R) (M:ℕ) (E:Set (ℤ→Bool)) (hE:MeasurableSet E) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (hLoc:∀η∈E,labTwoSided η∧∃k:ℤ,0<gapSequence η k∧gapSequence η 0+k.natAbs≤M∧
        ∀j,min k 0≤j→j≤max k 1→|orderPosition η j|≤R):
    (∫η in E,adjacentAnchorCost F η ∂palmMeasure ρ hρ hρ1)≤
      (2:ℝ)^(2*M+3)*(localWordFactor (R+4*(M:ℤ)+2) (2*M+3):ℝ)*
      ∑e∈localArrowAlphabet (R+4*(M:ℤ)+2),∫η,markedArrowCost e.1 e.2 F η ∂palmMeasure ρ hρ hρ1:=by
  let μ:=palmMeasure ρ hρ hρ1
  let B:=R+4*(M:ℤ)+2
  let N:=2*M+3
  haveI:IsProbabilityMeasure μ:=by unfold μ;infer_instance
  have hI:Integrable (adjacentAnchorCost F) μ:=Integrable.of_bound (adjacentAnchorCost_measurable F hF).stronglyMeasurable.aestronglyMeasurable ((2*C)^2)
    (Eventually.of_forall fun η=>by rw [Real.norm_eq_abs,abs_of_nonneg (adjacentAnchorCost_bound F C hC η).1];exact (adjacentAnchorCost_bound F C hC η).2)
  have hJ:=localWordCost_integrable ρ hρ hρ1 B F hF C hC N
  have H:(∫η in E,adjacentAnchorCost F η ∂μ)≤∫η in E,(2:ℝ)^N*localWordCost B F N η ∂μ:=by
    apply integral_mono_ae hI.integrableOn (hJ.const_mul _).integrableOn
    apply (ae_restrict_iff' hE).mpr
    apply Eventually.of_forall
    intro η hηE
    obtain ⟨hη,k,hk,hK,hP⟩:=hLoc η hηE
    let g:=gapSequence η
    change g 0+k.natAbs≤M at hK
    have hPg:∀j,min k 0≤j→j≤max k 1→|gapPosition g j|≤R:=by intro j hj hj';unfold g;rw [gapPosition_encode];exact hP j hj hj'
    obtain ⟨n,H,hn⟩:=localGapAnchorSwap_path g k R hR hk hPg
    have hB:R+4*((g 0+k.natAbs:ℕ):ℤ)+2≤B:=by unfold B;omega
    have Hc:=localMarkedGapPath_cost B F (localMarkedGapPath_widen H hB)
    have hdecode:gapDecode g=η:=gapDecode_encode η hη.1 hη.2
    have hshift:gapDecode (gapShift 1 g)=orderReroot η 1:=by
      have he:gapSequence (orderReroot η 1)=gapShift 1 g:=funext fun j=>gapSequence_reroot η 1 j hη.1 hη.2
      rw [←he,gapDecode_encode _ (orderReroot_unboundedRight η 1 hη.1 hη.2) (orderReroot_unboundedLeft η 1 hη.1 hη.2)]
    rw [hdecode,hshift] at Hc
    change adjacentAnchorCost F η≤_
    apply Hc.trans
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num: (1:ℝ)≤2) (by unfold N;omega)) (localWordCost_monotone B F η (by unfold N;omega)) (localWordCost_nonneg _ _ _ _) (by positivity)
  rw [integral_const_mul] at H
  have H2:=integral_mono_measure (μ:=μ.restrict E) (ν:=μ) Measure.restrict_le_self (Eventually.of_forall (localWordCost_nonneg B F N)) hJ
  have H3:=localWordCost_integral ρ hρ hρ1 B F hF C hC N
  apply H.trans
  rw [mul_assoc,←H3]
  exact mul_le_mul_of_nonneg_left H2 (by positivity)
#print axioms localArrowAlphabet_rateDomination
#print axioms localAnchorEnergy_comparison
end
end ASEP1D
