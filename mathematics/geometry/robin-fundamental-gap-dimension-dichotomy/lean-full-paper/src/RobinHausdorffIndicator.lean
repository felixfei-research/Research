import RobinHausdorffInterior
import RobinAmbientCut
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 800000
theorem region_hausdorff_outside (D : ℕ→Region dim) (K : Region dim)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {x : Point dim} (hx : x∉closure K.carrier) : ∀ᶠ n in atTop,x∉(D n).carrier := by
  obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
  filter_upwards [h.eventually_lt_const hr] with n hn
  intro hxD
  obtain ⟨y,hy,hxy⟩ := region_near_closure (D n) K hn x (subset_closure hxD)
  have hyb : y∈ball x r := by rw [mem_ball,dist_comm]; exact hxy
  exact hR hyb hy

theorem region_hausdorff_indicator (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0)) :
    ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)) := by
  have hAE : ∀ᵐ z ∂(volume:Measure (Point dim)),z∉frontier K.carrier := by
    rw [ae_iff]
    simpa using K.convex.addHaar_frontier (volume:Measure (Point dim))
  filter_upwards [ae_restrict_of_ae (s:=A.carrier) hAE] with z hz
  by_cases hzK:z∈K.carrier
  · have H := region_hausdorff_compact_inside D K h {z} isCompact_singleton (singleton_subset_iff.mpr hzK)
    apply tendsto_const_nhds.congr'
    filter_upwards [H] with n hn
    have hzD := hn (mem_singleton z)
    unfold ambientIndicator
    rw [indicator_of_mem hzD,indicator_of_mem hzK]
  · have hzC : z∉closure K.carrier := by
      intro hC
      apply hz
      change z∈closure K.carrier \ interior K.carrier
      exact ⟨hC,by rwa [K.open_carrier.interior_eq]⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [region_hausdorff_outside D K h hzC] with n hn
    unfold ambientIndicator
    rw [indicator_of_notMem hn,indicator_of_notMem hzK]
#print axioms region_hausdorff_outside
#print axioms region_hausdorff_indicator
end RobinFull
