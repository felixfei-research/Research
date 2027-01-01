import RobinCompactH1Smooth
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
variable {dim:ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1400000
theorem compact_smooth_neighborhood (K:Region dim) (f:Point dim→ℝ) (hf:ContDiff ℝ 1 f):
    ∃ g:Point dim→ℝ,∃ hg:ContDiff ℝ 1 g,HasCompactSupport g ∧
      (∀ z∈closure K.carrier,g=ᶠ[𝓝 z] f) ∧ H1SmoothValue K g hg=H1SmoothValue K f hf := by
  obtain ⟨R,hR⟩:=K.compactClosure.isBounded.exists_norm_le
  let B:ContDiffBump (0:Point dim):={ rIn:=max R 0+1, rOut:=max R 0+2, rIn_pos:=by positivity, rIn_lt_rOut:=by linarith }
  let g:Point dim→ℝ:=fun x=>B x*f x
  have hg:ContDiff ℝ 1 g:=B.contDiff.mul hf
  have hgc:HasCompactSupport g:=B.hasCompactSupport.mul_right
  have hEq (x:Point dim) (hx:x∈closure K.carrier):g=ᶠ[𝓝 x] f:=by
    have hB:x∈ball 0 B.rIn:=by
      rw [mem_ball,dist_zero_right]
      change ‖x‖<max R 0+1
      exact (hR x hx).trans_lt (by linarith [le_max_left R 0])
    filter_upwards [isOpen_ball.mem_nhds hB] with y hy
    unfold g
    rw [B.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
  refine ⟨g,hg,hgc,hEq,?_⟩
  apply Subtype.ext
  change regionJet K g hg=regionJet K f hf
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [(regionJet_mass K g hg).symm ▸ (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hg.continuous).coeFn_toLp,
      (regionJet_mass K f hf).symm ▸ (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hf.continuous).coeFn_toLp,
      ae_restrict_mem K.open_carrier.measurableSet] with z hz hz' hZ
    change massMap K.carrier (regionJet K g hg) z=massMap K.carrier (regionJet K f hf) z
    rw [hz,hz',(hEq z (subset_closure hZ)).eq_of_nhds]
  · ext i
    change (fun z=>partialMap K.carrier i (regionJet K g hg) z)=ᵐ[BulkMeasure K.carrier] (fun z=>partialMap K.carrier i (regionJet K f hf) z)
    rw [regionJet_partial,regionJet_partial]
    filter_upwards [(cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (partial_continuous hg i)).coeFn_toLp,
      (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (partial_continuous hf i)).coeFn_toLp,
      ae_restrict_mem K.open_carrier.measurableSet] with z hz hz' hZ
    rw [hz,hz']
    unfold bulkPartial
    rw [(hEq z (subset_closure hZ)).fderiv_eq]
#print axioms compact_smooth_neighborhood
end RobinFull
