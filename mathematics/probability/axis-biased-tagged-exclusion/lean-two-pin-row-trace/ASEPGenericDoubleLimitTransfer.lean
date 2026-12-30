import ASEPGenericProbabilityAbsoluteSquareBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepGenericUniformApproximationLimit {E:Type*} [SeminormedAddGroup E] (F:ℕ→ℕ→E) (G:ℕ→E) (c:ℕ→E) (C:E)
    (hF:∀j,Tendsto (F j) atTop (𝓝 (c j))) (hc:Tendsto c atTop (𝓝 C))
    (hApprox:∀ε:ℝ,0<ε→∃j:ℕ,‖c j-C‖<ε∧∀ᶠn:ℕ in atTop,‖G n-F j n‖≤ε):
    Tendsto G atTop (𝓝 C):=by
  rw [tendsto_iff_norm_sub_tendsto_zero] at *
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨j,hj,hA⟩:=hApprox (ε/4) (by positivity)
  filter_upwards [hA,((tendsto_iff_norm_sub_tendsto_zero).mp (hF j)).eventually (eventually_lt_nhds (show 0<ε/4 by positivity))] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  have H:‖G n-C‖≤‖G n-F j n‖+‖F j n-c j‖+‖c j-C‖:=by
    have he:G n-C=((G n-F j n)+(F j n-c j))+(c j-C):=by rw [sub_add_sub_cancel,sub_add_sub_cancel]
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  linarith

#print axioms asepGenericUniformApproximationLimit
end
end ASEPTwoPin
