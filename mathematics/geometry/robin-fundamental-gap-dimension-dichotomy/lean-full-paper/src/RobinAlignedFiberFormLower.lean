import RobinAlignedSliceProjection
noncomputable section
open Set Filter MeasureTheory Real
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
def alignedFiberPotential (K : DiameterAlignedBody) (β : ℝ) (f : Point 2→ℝ) (x : ℝ) :=
  alignedFiberGround K β x*(∫ y in Ioo (alignedFloorExt K x) (alignedRoofExt K x),(f (planeCart x y))^2)
def alignedFiberExcess (K : DiameterAlignedBody) (β : ℝ) (f : Point 2→ℝ) (x : ℝ) :=
  alignedFiberGap K β x*(∫ y in Ioo (alignedFloorExt K x) (alignedRoofExt K x),(alignedFiberRemainder K β f (x,y))^2)
def alignedFiberEnergy (K : DiameterAlignedBody) (β : ℝ) (f : Point 2→ℝ) (x : ℝ) :=
  (∫ y in Ioo (alignedFloorExt K x) (alignedRoofExt K x),(lineDeriv ℝ f (planeCart x y) (planeCart 0 1))^2)+
    β*((f (alignedRoofMap K x))^2+(f (alignedFloorMap K x))^2)
theorem aligned_fiber_potential_measurable (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ} (hf : Measurable f) :
    Measurable (alignedFiberPotential K β f) :=
  (aligned_fiber_ground_measurable K β).mul (measurable_slice_integral (aligned_floor_measurable K)
    (aligned_roof_measurable K) ((hf.comp euclideanCoordinates.symm.measurable).pow_const 2))
theorem aligned_fiber_excess_measurable (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ} (hf : Measurable f) :
    Measurable (alignedFiberExcess K β f) :=
  (aligned_fiber_gap_measurable K β).mul (measurable_slice_integral (aligned_floor_measurable K)
    (aligned_roof_measurable K) ((aligned_fiber_remainder_measurable K β hf).pow_const 2))
theorem aligned_fiber_potential_nonneg (K : DiameterAlignedBody) (β : ℝ) (f : Point 2→ℝ) (x : ℝ) :
    0≤alignedFiberPotential K β f x := by
  unfold alignedFiberPotential alignedFiberGround sliceGroundEnergy
  exact mul_nonneg (sq_nonneg _) (integral_nonneg (fun _=>sq_nonneg _))
theorem aligned_fiber_excess_nonneg (K : DiameterAlignedBody) {β : ℝ} (hβ : 0≤β) (f : Point 2→ℝ) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) : 0≤alignedFiberExcess K β f x := by
  unfold alignedFiberExcess alignedFiberGap
  have H:=slice_gap_energy_lower (aligned_width_positive K hx) hβ
  simp only [alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true]
  exact mul_nonneg ((by positivity : 0≤π^2/(K.roof x-K.floor x)^2).trans H) (integral_nonneg (fun _=>sq_nonneg _))
theorem aligned_fiber_energy_majorizes (K : DiameterAlignedBody) {β : ℝ} (hβ : 0≤β) {f : Point 2→ℝ}
    (hf : ContDiff ℝ 1 f) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    alignedFiberPotential K β f x+alignedFiberExcess K β f x≤alignedFiberEnergy K β f x := by
  unfold alignedFiberPotential alignedFiberExcess alignedFiberEnergy
  simp only [alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true]
  exact aligned_fiber_pointwise_lower K hβ hf hx
theorem aligned_vertical_continuous {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun z=>lineDeriv ℝ f z (planeCart 0 1)) := by
  have H:=hf.continuous_fderiv (by norm_num : (1:WithTop ℕ∞)≤1)
  have he : (fun z=>lineDeriv ℝ f z (planeCart 0 1))=fun z=>fderiv ℝ f z (planeCart 0 1) :=
    funext fun z=>(hf.differentiable (by norm_num) z).lineDeriv_eq_fderiv
  rw [he]
  exact H.clm_apply continuous_const
theorem aligned_fiber_energy_integrable (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) :
    Integrable (alignedFiberEnergy K β f) (volume.restrict (Ioo (0:ℝ) 1)) := by
  let J:=alignedRobinRegion K
  let F:=fun z=>lineDeriv ℝ f z (planeCart 0 1)
  have hF : Integrable (fun z=>F z^2) (BulkMeasure J.carrier):=
    (cont_memLp_bounded_region J.compactClosure subset_closure J.open_carrier.measurableSet (aligned_vertical_continuous hf)).integrable_sq
  have hB:=aligned_slice_integrability K hF
  have hB' : Integrable (fun x=>∫ y in Ioo (alignedFloorExt K x) (alignedRoofExt K x), (F (planeCart x y))^2)
      (volume.restrict (Ioo (0:ℝ) 1)) := by
    apply hB.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [alignedFloorExt,alignedRoofExt,Set.piecewise,hx]
  have hs : Integrable (fun z=>f z^2) (alignedSurface K):=(surface_cont_memLp (alignedRobinCentered K) hf.continuous).integrable_sq
  have hr : Integrable (fun z=>f z^2) (alignedRoofProjected K) :=
    hs.mono_measure ((Measure.le_add_right le_rfl).trans (aligned_projected_le_surface K))
  have hl : Integrable (fun z=>f z^2) (alignedFloorProjected K) :=
    hs.mono_measure ((Measure.le_add_left le_rfl).trans (aligned_projected_le_surface K))
  have hr' : Integrable (fun x=>f (alignedRoofMap K x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    hr.comp_aemeasurable (aligned_roof_map_measurable K).aemeasurable
  have hl' : Integrable (fun x=>f (alignedFloorMap K x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    hl.comp_aemeasurable (aligned_floor_map_measurable K).aemeasurable
  exact hB'.add ((hr'.add hl').const_mul β)
theorem aligned_fiber_potential_integrable (K : DiameterAlignedBody) {β : ℝ} (hβ : 0≤β) {f : Point 2→ℝ}
    (hf : ContDiff ℝ 1 f) :
    Integrable (alignedFiberPotential K β f) (volume.restrict (Ioo (0:ℝ) 1)) := by
  apply (aligned_fiber_energy_integrable K β hf).mono' (aligned_fiber_potential_measurable K β hf.continuous.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (aligned_fiber_potential_nonneg K β f x)]
  linarith [aligned_fiber_energy_majorizes K hβ hf hx,aligned_fiber_excess_nonneg K hβ f hx]
theorem aligned_fiber_excess_integrable (K : DiameterAlignedBody) {β : ℝ} (hβ : 0≤β) {f : Point 2→ℝ}
    (hf : ContDiff ℝ 1 f) :
    Integrable (alignedFiberExcess K β f) (volume.restrict (Ioo (0:ℝ) 1)) := by
  apply (aligned_fiber_energy_integrable K β hf).mono' (aligned_fiber_excess_measurable K β hf.continuous.measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (aligned_fiber_excess_nonneg K hβ f hx)]
  linarith [aligned_fiber_energy_majorizes K hβ hf hx,aligned_fiber_potential_nonneg K β f x]
#print axioms aligned_fiber_potential_measurable
#print axioms aligned_fiber_excess_measurable
#print axioms aligned_fiber_potential_nonneg
#print axioms aligned_fiber_excess_nonneg
#print axioms aligned_fiber_energy_majorizes
#print axioms aligned_vertical_continuous
#print axioms aligned_fiber_energy_integrable
#print axioms aligned_fiber_potential_integrable
#print axioms aligned_fiber_excess_integrable
end RobinFull
