import ASEP1DOrderPositionLocalAgreement
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def orderClamp (N:ℤ) (η:ℤ→Bool):ℤ→Bool:=fun x=>if |unsqueeze x|≤N then η x else true
theorem orderClamp_twoSided (N:ℤ) (η:ℤ→Bool):labTwoSided (orderClamp N η):=by
  constructor
  · intro k
    let x:=max k (max N 0+1)
    refine ⟨x,le_max_left _ _,?_⟩
    have hx:0≤x:=by unfold x;omega
    have hu:N < |unsqueeze x| :=by rw [unsqueeze,if_pos hx,abs_of_nonneg (by omega)];unfold x;omega
    exact if_neg (not_le_of_gt hu)
  · intro k
    let x:=min k (min (-N) 0-1)
    refine ⟨x,min_le_left _ _,?_⟩
    have hx:x<0:=by unfold x;omega
    have hu:N < |unsqueeze x| :=by rw [unsqueeze,if_neg (not_le.mpr hx),abs_of_neg hx];unfold x;omega
    exact if_neg (not_le_of_gt hu)
theorem orderClamp_palm (N:ℤ) (η:ℤ→Bool) (x:ℤ) (hx:|x|≤N):
    palmOccupation (orderClamp N η) x=palmOccupation η x:=by
  by_cases h:x=0
  · subst x;simp [palmOccupation]
  · simp [palmOccupation,h,orderClamp,unsqueeze_squeeze x h,hx]
theorem orderClamp_measurable (N:ℤ):Measurable (orderClamp N):=by
  apply measurable_pi_lambda
  intro x
  unfold orderClamp
  by_cases h:|unsqueeze x|≤N
  · simpa [h] using (measurable_pi_apply x:Measurable (fun η:ℤ→Bool=>η x))
  · simp [h]
theorem orderClamp_cylinder (N:ℤ) (F:(ℤ→Bool)→ℝ):orderPhysicalSupport N (F ∘ orderClamp N):=by
  intro η θ h
  apply congrArg F
  ext x
  unfold orderClamp
  split_ifs with hx
  · have H:=h (unsqueeze x) hx
    simpa [palmOccupation,unsqueeze_nonzero,squeeze_unsqueeze] using H
  · rfl
theorem gapSequence_clamp_exact (N:ℤ) (η:ℤ→Bool) (hη:labTwoSided η) (j:ℤ) (hN:0≤N)
    (h1:|orderPosition η j|≤N) (h2:|orderPosition η (j+1)|≤N):
    gapSequence (orderClamp N η) j=gapSequence η j:=by
  apply gapSequence_localAgreement η _ hη (orderClamp_twoSided N η) j N hN h1 h2
  intro x hx
  exact (orderClamp_palm N η x hx).symm
#print axioms orderClamp_twoSided
#print axioms orderClamp_palm
#print axioms orderClamp_measurable
#print axioms orderClamp_cylinder
#print axioms gapSequence_clamp_exact
end
end ASEP1D
