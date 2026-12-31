import BaurMagneticRellich
noncomputable section
open Real Set Filter Metric
open scoped Topology InnerProductSpace
namespace BaurAnnulus
set_option maxHeartbeats 1800000
variable {E F:Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

theorem baur_seqcompact_closed_ball_image (J:E→L[ℂ] F) (hc:BaurSequentialCompactLinear J) (C:ℝ):
    IsCompact (closure (J '' closedBall (0:E) C)) := by
  apply IsSeqCompact.isCompact
  intro x hx
  have H(n:ℕ):∃ u:E,‖u‖≤C ∧ dist (x n) (J u)<baurRellichEps n:=by
    obtain ⟨v,⟨u,hu,rfl⟩,hv⟩:=Metric.mem_closure_iff.mp (hx n) _ (baur_rellich_eps_pos n)
    exact ⟨u,by simpa [Metric.mem_closedBall,dist_zero_right] using hu,hv⟩
  choose u hu hdist using H
  obtain ⟨y,φ,hφ,hy⟩:=hc u ⟨C,hu⟩
  have hD:Tendsto (fun n=>dist (x (φ n)) (J (u (φ n)))) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (baur_rellich_eps_tendsto.comp hφ.tendsto_atTop)
      (fun _=>dist_nonneg) (fun n=>(hdist (φ n)).le)
  have hD':Tendsto (fun n=>dist (J (u (φ n))) y) atTop (𝓝 0):=tendsto_iff_dist_tendsto_zero.mp hy
  have H':=hD.add hD'
  simp only [zero_add] at H'
  have hlim:Tendsto (x∘φ) atTop (𝓝 y):=tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H' (fun _=>dist_nonneg) (fun n=>dist_triangle _ _ _))
  exact ⟨y,isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n=>hx (φ n)),φ,hφ,hlim⟩

theorem baur_resolvent_seqcompact (J:E→L[ℂ] F) (hc:BaurSequentialCompactLinear J):
    BaurSequentialCompactLinear (baurGenericResolvent J) := by
  intro x hx
  obtain ⟨C,hC⟩:=hx
  let A:=ContinuousLinearMap.adjoint J
  have H(n:ℕ):‖A (x n)‖≤‖A‖*C:=(A.le_opNorm (x n)).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
  obtain ⟨y,φ,hφ,hy⟩:=hc (fun n=>A (x n)) ⟨_,H⟩
  exact ⟨y,φ,hφ,hy⟩

theorem baur_form_resolvent_compact (A:BaurActualFormData E F) (hc:BaurSequentialCompactLinear A.J):
    IsCompact (closure (baurGenericResolvent A.J '' closedBall (0:F) 1)) :=
  baur_seqcompact_closed_ball_image _ (baur_resolvent_seqcompact A.J hc) 1

#print axioms baur_seqcompact_closed_ball_image
#print axioms baur_form_resolvent_compact
end BaurAnnulus
