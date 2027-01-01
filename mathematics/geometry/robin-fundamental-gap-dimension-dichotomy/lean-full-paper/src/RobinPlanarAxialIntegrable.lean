import RobinPlanarSliceTestSupport
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem planar_axial_integrable (K : Region 2) {F : ℝ→ℝ} (hF : Integrable F volume)
    (hm : Measurable F) {C : ℝ} (hC : 0≤C) (hBox : ∀ z∈K.carrier,|euclideanY z|≤C) :
    Integrable (fun z=>F (euclideanX z)) (BulkMeasure K.carrier) := by
  let S:=Icc (-C) C
  let G:=fun p : ℝ×ℝ=>‖F p.1‖*S.indicator (fun _=>(1:ℝ)) p.2
  have hS : Integrable (S.indicator (fun _=>(1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hG : Integrable G ((volume:Measure ℝ).prod volume):=hF.norm.mul_prod hS
  let f:=fun z=>F (euclideanX z)
  have hMe : Measurable (planarZeroFunc K f):=
    ((hm.comp euclideanX_lipschitz.continuous.measurable).indicator K.open_carrier.measurableSet).comp robinPlaneCLE.symm.continuous.measurable
  have hI : Integrable (planarZeroFunc K f) ((volume:Measure ℝ).prod volume) := by
    apply hG.mono' hMe.aestronglyMeasurable
    exact ae_of_all _ fun p=>by
      change ‖K.carrier.indicator f (planeCart p.1 p.2)‖≤G p
      by_cases hp:planeCart p.1 p.2∈K.carrier
      · have hY : p.2∈S:=abs_le.mp (hBox _ hp)
        rw [indicator_of_mem hp]
        simp only [f,planeCart_x,G,indicator_of_mem hY,mul_one]; exact le_rfl
      · rw [indicator_of_notMem hp,norm_zero]
        exact mul_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _=>zero_le_one) _)
  have hI' : Integrable (planarZeroFunc K f) (volume:Measure (ℝ×ℝ)) := hI
  have hInd : Integrable (K.carrier.indicator f) volume :=
    ((euclideanCoordinates_volumePreserving.symm euclideanCoordinates).integrable_comp_emb
      euclideanCoordinates.symm.measurableEmbedding).mp hI'
  exact (integrable_indicator_iff K.open_carrier.measurableSet).mp hInd
theorem planar_local_test_extend (K : Region 2) {φ : Point 2→ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hS : tsupport φ⊆K.carrier) (f : Point 2→ℝ) :
    planarZeroFunc K (fun z=>φ z*f z)=(fun p=>φ (planeCart p.1 p.2)*f (planeCart p.1 p.2)) := by
  funext p
  change K.carrier.indicator (fun z=>φ z*f z) (planeCart p.1 p.2)=_
  by_cases hp:planeCart p.1 p.2∈K.carrier
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp,Function.notMem_support.mp (fun h=>hp (hS (subset_tsupport _ h))),zero_mul]
theorem planar_local_partial_extend (K : Region 2) {φ : Point 2→ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hS : tsupport φ⊆K.carrier) (f : Point 2→ℝ) :
    planarZeroFunc K (fun z=>bulkPartial 0 φ z*f z)=(fun p=>bulkPartial 0 φ (planeCart p.1 p.2)*f (planeCart p.1 p.2)) := by
  funext p
  change K.carrier.indicator (fun z=>bulkPartial 0 φ z*f z) (planeCart p.1 p.2)=_
  by_cases hp:planeCart p.1 p.2∈K.carrier
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp]
    have hz : φ =ᶠ[𝓝 (planeCart p.1 p.2)] 0:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>hp (hS h))
    have H : bulkPartial 0 φ (planeCart p.1 p.2)=0:=by
      unfold bulkPartial
      rw [hz.fderiv_eq]
      simp
    rw [H,zero_mul]
#print axioms planar_axial_integrable
#print axioms planar_local_test_extend
#print axioms planar_local_partial_extend
end RobinFull
