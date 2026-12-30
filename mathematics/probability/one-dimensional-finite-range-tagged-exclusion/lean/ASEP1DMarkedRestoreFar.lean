import ASEP1DMarkedRestoreGlobalEnergy
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem markedRestore_far (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ) (hz:z≠0) (h:|z| < |u|):
    markedArrowUpdate u z η=orderArrowUpdate η u z:=by
  by_cases H:η∈orderArrowGateSet u z
  · have hr:ordinaryRankIncrement (palmOccupation η) 0 u z=0:=by
      by_contra! hr
      exact not_lt_of_ge (markedRank_postCrossedGeometry η hη u z hz H.1 H.2 hr).1 h
    rw [markedOrderArrow_rankRelation η hη u z hz H.1 H.2,hr,orderReroot_zero]
  · rw [markedArrow_rejected η u z hz H]
    symm
    unfold orderArrowUpdate
    exact if_neg H
theorem markedRestore_far_integral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (F:(ℤ→Bool)→ℝ) (u z:ℤ) (hz:z≠0) (h:|z| < |u|):
    (∫η,(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2 ∂palmMeasure ρ hρ hρ1)=0:=by
  have H:(fun η=>(F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2)=ᵐ[palmMeasure ρ hρ hρ1] (fun _=>0):=by
    filter_upwards [ae_rightOccupied ρ hρ hρ1,ae_leftOccupied ρ hρ hρ1] with η hr hl
    change (F (markedArrowUpdate u z η)-F (orderArrowUpdate η u z))^2=0
    rw [markedRestore_far η ⟨hr,hl⟩ u z hz h]
    ring
  rw [integral_congr_ae H,integral_zero]
theorem markedFiniteEnergy_mono (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (R T:ℤ) (hRT:R≤T) (F:(ℤ→Bool)→ℝ):
    markedFiniteEnergy ρ hρ hρ1 S p R F≤markedFiniteEnergy ρ hρ hρ1 S p T F:=by
  unfold markedFiniteEnergy
  apply Finset.sum_le_sum
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (hp z)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu;rw [Finset.mem_Icc] at hu ⊢;omega
  · intro u hu hn
    exact markedArrowCost_integral_nonneg ρ hρ hρ1 u z F
#print axioms markedRestore_far
#print axioms markedRestore_far_integral
#print axioms markedFiniteEnergy_mono
end
end ASEP1D
