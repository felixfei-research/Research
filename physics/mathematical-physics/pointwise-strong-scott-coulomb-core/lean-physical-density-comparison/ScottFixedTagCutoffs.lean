import ScottActualScaledGroundCutoffEnergy
import ScottDilatedCutoff

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
open ScottFourier
local notation "X" => Space 3
local notation "e_i" => ScottFourier.tagBasis
set_option maxHeartbeats 1000000

theorem bump_tag_eventual_zero (f:ContDiffBump (0:X))(x:X)(hx:f.rOut<‖x‖):
    (f:X→ℝ)=ᶠ[𝓝 x] (fun _=>0):=by
  filter_upwards [(continuous_norm.continuousAt (x:=x)).eventually (Ioi_mem_nhds hx)] with y hy
  exact f.zero_of_le_dist (by simpa [dist_zero_right] using hy.le)

theorem bump_tag_dir_zero (f:ContDiffBump (0:X))(x:X)(hx:f.rOut<‖x‖)(j:Fin 3):
    ScottFourier.realDirDeriv f (e_i j) x=0:=by
  unfold ScottFourier.realDirDeriv
  rw [(bump_tag_eventual_zero f x hx).fderiv_eq]
  simp

theorem bump_tag_second_zero (f:ContDiffBump (0:X))(x:X)(hx:f.rOut<‖x‖)(i j:Fin 3):
    ScottFourier.realDirDeriv (ScottFourier.realDirDeriv f (e_i j)) (e_i i) x=0:=by
  have he:ScottFourier.realDirDeriv f (e_i j)=ᶠ[𝓝 x] (fun _=>0):=by
    filter_upwards [(bump_tag_eventual_zero f x hx).fderiv (𝕜:=ℝ)] with y hy
    unfold ScottFourier.realDirDeriv
    rw [hy]
    simp
  change fderiv ℝ (ScottFourier.realDirDeriv f (e_i j)) x (e_i i)=0
  rw [he.fderiv_eq]
  simp

theorem bump_tag_slope_zero (f:ContDiffBump (0:X))(x:X)(hx:f.rOut<‖x‖):
    cutoffSlope f x=0:=by
  simp [cutoffSlope,realGradientSq,bump_tag_dir_zero f x hx]

theorem bump_tag_laplacian_zero (f:ContDiffBump (0:X))(x:X)(hx:f.rOut<‖x‖):
    tagLaplacian f x=0:=by
  simp [tagLaplacian,bump_tag_second_zero f x hx]

/-- Fixed compact smooth bumps with radius strictly less than four
satisfy every actual geometric value, slope and Laplacian bound needed
by the local physical force estimate, with genuine finite constants. -/
theorem actual_bump_tag_cutoff (f:ContDiffBump (0:X))(hR:f.rOut<4):
    ∃ D L:ℝ,TagCutoff f D ∧ 0≤L ∧ (∀ x,|tagLaplacian f x|≤L) ∧
      (∀ x,x∉ball (0:X) 4→tagLaplacian f x=0):=by
  have hc:ContDiff ℝ 2 (f:X→ℝ):=f.contDiff
  have hS:HasCompactSupport (cutoffSlope f):=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) 4)
    intro x hx
    by_contra hn
    have hh:4<‖x‖:=by simpa only [mem_closedBall,dist_zero_right,not_le] using hn
    exact hx (bump_tag_slope_zero f x (hR.trans hh))
  have hT:HasCompactSupport (tagLaplacian f):=by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) 4)
    intro x hx
    by_contra hn
    have hh:4<‖x‖:=by simpa only [mem_closedBall,dist_zero_right,not_le] using hn
    exact hx (bump_tag_laplacian_zero f x (hR.trans hh))
  obtain ⟨D,hD⟩:=(cutoffSlope_continuous f hc).bounded_above_of_compact_support hS
  obtain ⟨L,hL⟩:=(tagLaplacian_continuous f hc).bounded_above_of_compact_support hT
  have hNorm (x:X)(hx:x∉ball (0:X) 4):4≤‖x‖:=by simpa only [mem_ball,dist_zero_right,not_lt] using hx
  refine ⟨D,L,⟨hc,(norm_nonneg _).trans (hD 0),?_,?_,?_,?_⟩,
    (norm_nonneg _).trans (hL 0),?_,?_⟩
  · intro x
    rw [abs_of_nonneg f.nonneg]
    exact f.le_one
  · intro x
    exact (show cutoffSlope f x=‖cutoffSlope f x‖ from (Real.norm_of_nonneg (cutoffSlope_nonneg _ _)).symm) ▸ hD x
  · intro x hx
    exact f.zero_of_le_dist (by simpa only [dist_zero_right] using hR.le.trans (hNorm x hx))
  · intro x hx
    exact bump_tag_slope_zero f x (hR.trans_le (hNorm x hx))
  · intro x
    exact hL x
  · intro x hx
    exact bump_tag_laplacian_zero f x (hR.trans_le (hNorm x hx))

end
end ScottKinetic
#print axioms ScottKinetic.actual_bump_tag_cutoff
