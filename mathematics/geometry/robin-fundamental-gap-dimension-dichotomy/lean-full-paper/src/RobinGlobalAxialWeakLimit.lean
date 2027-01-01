import RobinGlobalWeakAxial
import RobinAlignedEndpointH1
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
set_option maxHeartbeats 1200000
theorem global_test_mass_readout (D:Region 2) (u:H1 D) {f:Point 2→ℝ}
    (hf:Function.support f⊆D.carrier) :
    (∫ z,f z*globalH1Mass D u z)=∫ z,f z*H1Mass D u z ∂BulkMeasure D.carrier := by
  rw [←integral_indicator D.open_carrier.measurableSet]
  apply integral_congr_ae
  filter_upwards [zero_extend_ae D (H1Mass D u)] with z hz
  change globalH1Mass D u z=D.carrier.indicator (H1Mass D u) z at hz
  rw [hz]
  by_cases h:z∈D.carrier <;> simp [h]
theorem global_test_partial_readout (D:Region 2) (u:H1 D) (i:Fin 2) {f:Point 2→ℝ} :
    (∫ z,f z*globalPartial D u i z)=∫ z,f z*partialMap D.carrier i u.val z ∂BulkMeasure D.carrier := by
  rw [←integral_indicator D.open_carrier.measurableSet]
  apply integral_congr_ae
  filter_upwards [zero_extend_ae D (partialMap D.carrier i u.val)] with z hz
  change globalPartial D u i z=D.carrier.indicator (partialMap D.carrier i u.val) z at hz
  rw [hz]
  by_cases h:z∈D.carrier <;> simp [h]
theorem global_axial_weak_limit (D:ℕ→Region 2) (u:∀ n,H1 (D n)) (V P:Lp ℝ 2 (volume:Measure (Point 2)))
    (hV:Tendsto (fun n=>globalH1Mass (D n) (u n)) atTop (𝓝 V))
    (hP:∀ L:Lp ℝ 2 (volume:Measure (Point 2))→L[ℝ]ℝ,
      Tendsto (fun n=>L (globalPartial (D n) (u n) 0)) atTop (𝓝 (L P)))
    {f:Point 2→ℝ} (hf:ContDiff ℝ 1 f) (hc:HasCompactSupport f)
    (hs:∀ᶠ n in atTop,tsupport f⊆(D n).carrier) :
    (∫ z,f z*P z)= -(∫ z,bulkPartial 0 f z*V z) := by
  let μ:Measure (Point 2):=volume
  have hfL:MemLp f 2 μ:=hf.continuous.memLp_of_hasCompactSupport hc
  have hdC:HasCompactSupport (bulkPartial 0 f):=HasCompactSupport.of_support_subset_isCompact hc ((bulk_partial_support 0).trans subset_rfl)
  have hdL:MemLp (bulkPartial 0 f) 2 μ:=(partial_continuous hf 0).memLp_of_hasCompactSupport hdC
  let A:Lp ℝ 2 μ→L[ℝ]ℝ:=innerSL ℝ (hfL.toLp f)
  let B:Lp ℝ 2 μ→L[ℝ]ℝ:=innerSL ℝ (hdL.toLp (bulkPartial 0 f))
  have hA:=hP A
  have hB:=B.continuous.continuousAt.tendsto.comp hV
  have hEq:∀ᶠ n in atTop,A (globalPartial (D n) (u n) 0)= -B (globalH1Mass (D n) (u n)) := by
    filter_upwards [hs] with n hn
    change ⟪hfL.toLp f,globalPartial (D n) (u n) 0⟫_ℝ= -⟪hdL.toLp (bulkPartial 0 f),globalH1Mass (D n) (u n)⟫_ℝ
    rw [fixed_memLp_inner,fixed_memLp_inner,global_test_partial_readout,global_test_mass_readout (D n) (u n) ((bulk_partial_support 0).trans hn)]
    have H:=graph_weak (D n) (u n) 0 f hf hc hn
    rw [bulk_pair_integral,bulk_pair_integral] at H
    exact H
  have H:=tendsto_nhds_unique_of_eventuallyEq hA hB.neg hEq
  change ⟪hfL.toLp f,P⟫_ℝ= -⟪hdL.toLp (bulkPartial 0 f),V⟫_ℝ at H
  rwa [fixed_memLp_inner,fixed_memLp_inner] at H
#print axioms global_axial_weak_limit
end RobinFull
