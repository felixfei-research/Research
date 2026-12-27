import ScottFixedTagCutoffs

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
open ScottFourier
local notation "X" => Space 3

def scottOuterTagBump:ContDiffBump (0:X):=⟨3,7/2,by norm_num,by norm_num⟩
def scottInnerTagBump:ContDiffBump (0:X):=⟨3/2,5/2,by norm_num,by norm_num⟩

theorem actual_scott_nested_cutoffs:
    NestedDerivativeCutoffs (scottOuterTagBump:X→ℝ) (scottInnerTagBump:X→ℝ):=by
  intro x i hx
  have hx':‖x‖<3:=by
    by_contra hn
    apply hx
    exact bump_tag_dir_zero scottInnerTagBump x
      ((show scottInnerTagBump.rOut<3 by norm_num [scottInnerTagBump]).trans_le (le_of_not_gt hn)) i
  have hmem:x∈ball (0:X) scottOuterTagBump.rIn:=by
    simpa [mem_ball,dist_zero_right,scottOuterTagBump] using hx'
  have he:=scottOuterTagBump.eventuallyEq_one_of_mem_ball hmem
  refine ⟨he.eq_of_nhds,?_⟩
  unfold realDirDeriv
  rw [he.fderiv_eq]
  simp

theorem actual_scott_inner_one (x:X)(hx:x∈ball (0:X) 1):
    scottInnerTagBump x=1:=by
  apply scottInnerTagBump.one_of_mem_closedBall
  have hh:‖x‖<1:=by simpa [mem_ball,dist_zero_right] using hx
  simpa [mem_closedBall,dist_zero_right,scottInnerTagBump] using hh.le.trans (by norm_num: (1:ℝ)≤3/2)

/-- Universal concrete nested cutoffs, both confined to the radius-four
cell and the inner one identically one on the required radius-one cell.
Their derivative and Laplacian constants are independent of nuclei,
charges, electron number, scale, and physical ground vector. -/
theorem actual_fixed_scott_cutoffs:
    ∃ D₁ D₂ L₁ L₂:ℝ,
      TagCutoff scottOuterTagBump D₁ ∧ TagCutoff scottInnerTagBump D₂ ∧
      ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (scottInnerTagBump:X→ℝ) ∧
      0≤L₁ ∧ 0≤L₂ ∧ NestedDerivativeCutoffs scottOuterTagBump scottInnerTagBump ∧
      (∀ x,|tagLaplacian scottOuterTagBump x|≤L₁) ∧
      (∀ x,|tagLaplacian scottInnerTagBump x|≤L₂) ∧
      (∀ x,x∉ball (0:X) 4→tagLaplacian scottInnerTagBump x=0) ∧
      (∀ x∈ball (0:X) 1,scottInnerTagBump x=1):=by
  obtain ⟨D₁,L₁,h₁,hL₁,h₁B,_⟩:=actual_bump_tag_cutoff scottOuterTagBump (by norm_num [scottOuterTagBump])
  obtain ⟨D₂,L₂,h₂,hL₂,h₂B,h₂S⟩:=actual_bump_tag_cutoff scottInnerTagBump (by norm_num [scottInnerTagBump])
  exact ⟨D₁,D₂,L₁,L₂,h₁,h₂,scottInnerTagBump.contDiff,hL₁,hL₂,actual_scott_nested_cutoffs,
    h₁B,h₂B,h₂S,actual_scott_inner_one⟩

end
end ScottKinetic
#print axioms ScottKinetic.actual_scott_nested_cutoffs
#print axioms ScottKinetic.actual_fixed_scott_cutoffs
