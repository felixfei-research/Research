import ASEP1DCentralGapClamp
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
def centralGapExitQuadratic (K R:ℕ) (η:ℤ→Bool):ℝ:=centralGapClipped R η*(2*(K:ℝ)-centralGapClipped R η)
theorem centralGapExitQuadratic_support (K R:ℕ):orderPhysicalSupport (R:ℤ) (centralGapExitQuadratic K R):=by
  intro η ξ h
  unfold centralGapExitQuadratic
  rw [centralGapClipped_support R η ξ h]
theorem centralGapExitQuadratic_measurable (K R:ℕ):Measurable (centralGapExitQuadratic K R):=
  (centralGapClipped_measurable R).mul (measurable_const.sub (centralGapClipped_measurable R))
theorem centralGapExitQuadratic_bounded (K R:ℕ) (η:ℤ→Bool):|centralGapExitQuadratic K R η|≤(R:ℝ)*(2*K+R):=by
  unfold centralGapExitQuadratic
  rw [abs_mul]
  apply mul_le_mul (centralGapClipped_bound R η) _ (abs_nonneg _) (by positivity)
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity:0≤2*(K:ℝ))];gcongr;exact centralGapClipped_bound R η)
theorem centralGapClipped_interior (K R:ℕ) (L:ℤ) (hR:(K:ℤ)+L≤R) (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ)
    (hz:z≠0) (hZ:|z|≤L) (hN:(gapSequence η 0:ℤ)<K):
    centralGapClipped R (orderArrowUpdate η u z)-centralGapClipped R η=(centralGapDelta η u z:ℝ):=by
  have H:=centralGap_jump_bound η hη u z hz
  rw [abs_le] at H
  unfold centralGapDelta at H ⊢
  rw [centralGapClipped_exact R η hη,centralGapClipped_exact R _ (orderArrowUpdate_twoSided η u z hη)]
  have ha:gapSequence η 0≤R:=by omega
  have hb:gapSequence (orderArrowUpdate η u z) 0≤R:=by omega
  rw [min_eq_right ha,min_eq_right hb]
  push_cast
  rfl
theorem centralGapExitQuadratic_delta (K R:ℕ) (L:ℤ) (hR:(K:ℤ)+L≤R) (η:ℤ→Bool) (hη:labTwoSided η) (u z:ℤ)
    (hz:z≠0) (hZ:|z|≤L) (hN:(gapSequence η 0:ℤ)<K):
    centralGapExitQuadratic K R (orderArrowUpdate η u z)-centralGapExitQuadratic K R η=
      2*((K:ℝ)-(gapSequence η 0:ℝ))*(centralGapDelta η u z:ℝ)-(centralGapDelta η u z:ℝ)^2:=by
  have h:=centralGapClipped_interior K R L hR η hη u z hz hZ hN
  have hL0:0≤L:=(abs_nonneg z).trans hZ
  have he:centralGapClipped R η=(gapSequence η 0:ℝ):=by rw [centralGapClipped_exact R η hη,min_eq_right (by omega:gapSequence η 0≤R)]
  unfold centralGapExitQuadratic
  rw [he] at h ⊢
  rw [show centralGapClipped R (orderArrowUpdate η u z)=(centralGapDelta η u z:ℝ)+(gapSequence η 0:ℝ) by linarith]
  ring
#print axioms centralGapExitQuadratic_support
#print axioms centralGapExitQuadratic_measurable
#print axioms centralGapExitQuadratic_bounded
#print axioms centralGapClipped_interior
#print axioms centralGapExitQuadratic_delta
end
end ASEP1D
