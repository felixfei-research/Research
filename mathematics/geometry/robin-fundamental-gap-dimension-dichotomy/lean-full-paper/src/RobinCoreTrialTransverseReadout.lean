import RobinCoreTrialMassReadout
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem physical_core_trial_transverse (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β) {g:ℝ→ℝ}
    (hSupp:∀ x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),g x=0)
    (hCont:Continuous (physicalCoreTrial K β hβ g))
    (u:H1 (alignedRobinRegion K))
    (hu:(partialMap (alignedRobinRegion K).carrier 1 u.val:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier]
      fun z=>lineDeriv ℝ (physicalCoreTrial K β hβ g) z (EuclideanSpace.single (1:Fin 2) 1)) :
    ‖partialMap (alignedRobinRegion K).carrier 1 u.val‖^2+
      β*(∫ x in Ioo (0:ℝ) 1,(physicalCoreTrial K β hβ g (alignedRoofMap K x))^2+
          (physicalCoreTrial K β hβ g (alignedFloorMap K x))^2)=
      ∫ x in Ioo (0:ℝ) 1,sliceUnitMu β (K.width x)*coreTrialSliceMass K β g x := by
  let J:=alignedRobinRegion K
  let f:=physicalCoreTrial K β hβ g
  let D (z:Point 2):=lineDeriv ℝ f z (EuclideanSpace.single (1:Fin 2) 1)
  have hD:MemLp D 2 (BulkMeasure J.carrier):=MemLp.ae_eq hu (Lp.memLp (partialMap J.carrier 1 u.val))
  have hN : ‖partialMap J.carrier 1 u.val‖^2=∫ z,(D z)^2 ∂BulkMeasure J.carrier := by
    rw [←show (Lp.memLp (partialMap J.carrier 1 u.val)).toLp (partialMap J.carrier 1 u.val)=partialMap J.carrier 1 u.val from Lp.toLp_coeFn _ _,real_memLp_norm_sq_integral]
    exact integral_congr_ae (hu.mono fun _ h=>congrArg (fun t:ℝ=>t^2) h)
  have hS : Integrable (fun z=>f z^2) (alignedSurface K):=(surface_cont_memLp (alignedRobinCentered K) hCont).integrable_sq
  have hr : Integrable (fun z=>f z^2) (alignedRoofProjected K):=
    hS.mono_measure ((Measure.le_add_right le_rfl).trans (aligned_projected_le_surface K))
  have hl : Integrable (fun z=>f z^2) (alignedFloorProjected K):=
    hS.mono_measure ((Measure.le_add_left le_rfl).trans (aligned_projected_le_surface K))
  have hr' : Integrable (fun x=>f (alignedRoofMap K x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    hr.comp_aemeasurable (aligned_roof_map_measurable K).aemeasurable
  have hl' : Integrable (fun x=>f (alignedFloorMap K x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    hl.comp_aemeasurable (aligned_floor_map_measurable K).aemeasurable
  change _+β*(∫ x in Ioo (0:ℝ) 1,(f (alignedRoofMap K x))^2+(f (alignedFloorMap K x))^2)=_
  have hS' : Integrable (fun x=>β*(f (alignedRoofMap K x)^2+f (alignedFloorMap K x)^2)) (volume.restrict (Ioo (0:ℝ) 1)):=by
    simpa only [Pi.add_apply] using ((hr'.add hl').const_mul β)
  rw [hN,aligned_bulk_fubini K hD.integrable_sq,←integral_const_mul,←integral_add (aligned_slice_integrability K hD.integrable_sq) hS']
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  let v (y:ℝ):=g x*sliceShiftMode (K.floor x) (K.roof x) β y
  have hEq : (∫ y in Ioo (K.floor x) (K.roof x),(D (planeCart x y))^2)=∫ y in Ioo (K.floor x) (K.roof x),(deriv v y)^2 := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    change (lineDeriv ℝ f (planeCart x y) (EuclideanSpace.single (1:Fin 2) 1))^2=_
    rw [core_trial_vertical_derivative K hβ hSupp hx hy]
  have hR : f (alignedRoofMap K x)=v (K.roof x):=by
    unfold alignedRoofMap alignedRoofExt
    simp only [Set.piecewise,hx,if_true]
    exact physical_core_trial_value K hβ hSupp hx ⟨(aligned_width_positive K hx).le,le_rfl⟩
  have hL : f (alignedFloorMap K x)=v (K.floor x):=by
    unfold alignedFloorMap alignedFloorExt
    simp only [Set.piecewise,hx,if_true]
    exact physical_core_trial_value K hβ hSupp hx ⟨le_rfl,(aligned_width_positive K hx).le⟩
  change (∫ y in Ioo (K.floor x) (K.roof x),(D (planeCart x y))^2)+β*((f (alignedRoofMap K x))^2+(f (alignedFloorMap K x))^2)=_
  rw [hEq,hR,hL,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (aligned_width_positive K hx).le]
  have H:=slice_scaled_mode_form_exact (aligned_width_positive K hx) hβ.le (g x)
  unfold sliceRobinForm at H
  change (∫ y in (K.floor x)..(K.roof x),(deriv v y)^2)+β*((v (K.roof x))^2+(v (K.floor x))^2)=_
  rw [add_comm (v (K.roof x)^2)]
  have hMu : sliceGroundEnergy (K.floor x) (K.roof x) β=sliceUnitMu β (K.width x) := by
    unfold sliceGroundEnergy sliceUnitMu sliceHalfWidth DiameterAlignedBody.width; congr 3 <;> ring
  rw [←hMu]
  exact H
#print axioms physical_core_trial_transverse
end RobinFull
