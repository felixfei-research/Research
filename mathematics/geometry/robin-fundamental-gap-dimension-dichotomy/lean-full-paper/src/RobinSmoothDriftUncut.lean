import RobinSmoothDriftForm
import RobinCompactSmoothNeighborhood
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff InnerProductSpace BigOperators
namespace RobinFull
variable {dim:ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1800000
theorem smooth_drift_uncut (K:CenteredRegion dim) (hd:0<dim) (β:ℝ)
    {f:Point dim→ℝ} (hf:ContDiff ℝ 1 f)
    (F:Fin dim→Point dim→ℝ) (hF:∀ i,ContDiff ℝ 1 (F i)):
    robinActualQ K β (H1SmoothValue K.region f hf)=
      (∫ x,∑ i:Fin dim,(bulkPartial i f x-F i x*f x)^2 ∂BulkMeasure K.region.carrier)+
      (∫ x,(-(∑ i:Fin dim,bulkPartial i (F i) x)-(∑ i:Fin dim,(F i x)^2))*f x^2 ∂BulkMeasure K.region.carrier)+
      (∫ x,(β+∑ i:Fin dim,outwardCovector K.region K.center x (EuclideanSpace.single i 1)*F i x)*f x^2 ∂surfaceMeasure K) := by
  obtain ⟨g,hg,hgc,hEq,hH⟩:=compact_smooth_neighborhood K.region f hf
  rw [←hH,smooth_drift_form K hd β hg hgc F hF]
  congr 1
  · congr 1
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem K.region.open_carrier.measurableSet] with x hx
      have H:=hEq x (subset_closure hx)
      have Hp (i:Fin dim):bulkPartial i g x=bulkPartial i f x:=by unfold bulkPartial;rw [H.fderiv_eq]
      simp_rw [Hp,H.eq_of_nhds]
    · apply integral_congr_ae
      filter_upwards [ae_restrict_mem K.region.open_carrier.measurableSet] with x hx
      rw [(hEq x (subset_closure hx)).eq_of_nhds]
  · apply integral_congr_ae
    filter_upwards [radial_surface_supported K] with x hx
    rw [(hEq x (frontier_subset_closure hx)).eq_of_nhds]
#print axioms smooth_drift_uncut
end RobinFull
