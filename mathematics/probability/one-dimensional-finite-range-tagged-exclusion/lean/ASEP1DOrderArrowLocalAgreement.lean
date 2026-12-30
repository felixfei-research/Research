import ASEP1DGapCylinderGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem orderArrowUpdate_localAgreement (η θ:ℤ→Bool) (R L u z:ℤ) (hR:0≤R) (hL:0≤L) (hZ:|z|≤L)
    (h:∀x,|x|≤R+2*L→palmOccupation η x=palmOccupation θ x):
    ∀x,|x|≤R→palmOccupation (orderArrowUpdate η u z) x=palmOccupation (orderArrowUpdate θ u z) x:=by
  intro x hx
  let F:(ℤ→Bool)→ℝ:=fun η=>if palmOccupation η x then 1 else 0
  have hF:orderPhysicalSupport R F:=by
    intro a b hab;unfold F;rw [hab x hx]
  have E:=orderArrowIncrement_support R L hR hL u z hZ F hF η θ h
  change F (orderArrowUpdate η u z)-F η=F (orderArrowUpdate θ u z)-F θ at E
  have E0:F η=F θ:=hF η θ (fun y hy=>h y (by omega))
  have E1:F (orderArrowUpdate η u z)=F (orderArrowUpdate θ u z):=by linarith
  unfold F at E1
  by_cases h1:palmOccupation (orderArrowUpdate η u z) x <;>
    by_cases h2:palmOccupation (orderArrowUpdate θ u z) x <;> simp_all
theorem gapCylinder_localPhysical (V:Finset ℤ) (F:(ℤ→ℕ)→ℝ) (hF:gapCylinderSupport V F) (η:ℤ→Bool) (hη:labTwoSided η):
    ∃R:ℤ,0≤R∧∀θ:ℤ→Bool,labTwoSided θ→(∀x,|x|≤R→palmOccupation η x=palmOccupation θ x)→
      F (gapSequence θ)=F (gapSequence η):=by
  let R:ℤ:=∑j∈V,(|orderPosition η j|+|orderPosition η (j+1)|)
  refine ⟨R,Finset.sum_nonneg (fun j hj=>by positivity),?_⟩
  intro θ hθ h
  apply hF
  intro j hj
  have H:|orderPosition η j|+|orderPosition η (j+1)|≤R:=Finset.single_le_sum
    (f:=fun j=>|orderPosition η j|+|orderPosition η (j+1)|) (fun i hi=>by positivity) hj
  exact gapSequence_localAgreement η θ hη hθ j R (by linarith [abs_nonneg (orderPosition η j),abs_nonneg (orderPosition η (j+1))]) (by linarith [abs_nonneg (orderPosition η (j+1))]) (by linarith [abs_nonneg (orderPosition η j)]) h
#print axioms orderArrowUpdate_localAgreement
#print axioms gapCylinder_localPhysical
end
end ASEP1D
