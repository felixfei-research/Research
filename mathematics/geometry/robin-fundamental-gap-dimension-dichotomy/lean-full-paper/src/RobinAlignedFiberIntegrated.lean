import RobinAlignedFiberFormLower
noncomputable section
open Set Filter MeasureTheory Real
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 900000
theorem aligned_fiber_energy_integral (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Ioo (0:ℝ) 1,alignedFiberEnergy K β f x)=
      (∫ z,(lineDeriv ℝ f z (planeCart 0 1))^2 ∂BulkMeasure (alignedRobinRegion K).carrier)+
        β*(∫ x in Ioo (0:ℝ) 1,(f (alignedRoofMap K x))^2+(f (alignedFloorMap K x))^2) := by
  let J:=alignedRobinRegion K
  let F:=fun z=>lineDeriv ℝ f z (planeCart 0 1)
  have hF : Integrable (fun z=>F z^2) (BulkMeasure J.carrier):=
    (cont_memLp_bounded_region J.compactClosure subset_closure J.open_carrier.measurableSet (aligned_vertical_continuous hf)).integrable_sq
  have hB:=aligned_slice_integrability K hF
  have hs : Integrable (fun z=>f z^2) (alignedSurface K):=(surface_cont_memLp (alignedRobinCentered K) hf.continuous).integrable_sq
  have hr : Integrable (fun z=>f z^2) (alignedRoofProjected K) :=
    hs.mono_measure ((Measure.le_add_right le_rfl).trans (aligned_projected_le_surface K))
  have hl : Integrable (fun z=>f z^2) (alignedFloorProjected K) :=
    hs.mono_measure ((Measure.le_add_left le_rfl).trans (aligned_projected_le_surface K))
  have hr' : Integrable (fun x=>f (alignedRoofMap K x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    hr.comp_aemeasurable (aligned_roof_map_measurable K).aemeasurable
  have hl' : Integrable (fun x=>f (alignedFloorMap K x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    hl.comp_aemeasurable (aligned_floor_map_measurable K).aemeasurable
  have he : (∫ x in Ioo (0:ℝ) 1,alignedFiberEnergy K β f x)=
      ∫ x in Ioo (0:ℝ) 1,(∫ y in Ioo (K.floor x) (K.roof x),(F (planeCart x y))^2)+
      β*((f (alignedRoofMap K x))^2+(f (alignedFloorMap K x))^2) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [alignedFiberEnergy,F,alignedFloorExt,alignedRoofExt,Set.piecewise,hx]
  have hS : Integrable (fun x=>β*(f (alignedRoofMap K x)^2+f (alignedFloorMap K x)^2)) (volume.restrict (Ioo (0:ℝ) 1)) := (hr'.add hl').const_mul β
  rw [he,integral_add hB hS,integral_const_mul,←aligned_bulk_fubini K hF]
theorem aligned_fiber_integrated_lower (K : DiameterAlignedBody) {β : ℝ} (hβ : 0≤β)
    {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Ioo (0:ℝ) 1,alignedFiberPotential K β f x)+
      (∫ x in Ioo (0:ℝ) 1,alignedFiberExcess K β f x)≤
      (∫ z,(lineDeriv ℝ f z (planeCart 0 1))^2 ∂BulkMeasure (alignedRobinRegion K).carrier)+
        β*(∫ z,(f z)^2 ∂alignedSurface K) := by
  have hP:=aligned_fiber_potential_integrable K hβ hf
  have hR:=aligned_fiber_excess_integrable K hβ hf
  have hE:=aligned_fiber_energy_integrable K β hf
  have H := integral_mono_ae (hP.add hR) hE (show ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),
       alignedFiberPotential K β f x+alignedFiberExcess K β f x≤alignedFiberEnergy K β f x from
       (ae_restrict_mem measurableSet_Ioo).mono fun _ hx=>aligned_fiber_energy_majorizes K hβ hf hx)
  change (∫ x in Ioo (0:ℝ) 1,alignedFiberPotential K β f x+alignedFiberExcess K β f x)≤_ at H
  rw [integral_add hP hR,aligned_fiber_energy_integral K β hf] at H
  have hs : Integrable (fun z=>f z^2) (alignedSurface K):=(surface_cont_memLp (alignedRobinCentered K) hf.continuous).integrable_sq
  have HB:=aligned_surface_integral_lower K hs (hf.continuous.measurable.pow_const 2) (fun _=>sq_nonneg _)
  exact H.trans (add_le_add_left (mul_le_mul_of_nonneg_left HB hβ) _)
#print axioms aligned_fiber_energy_integral
#print axioms aligned_fiber_integrated_lower
end RobinFull
