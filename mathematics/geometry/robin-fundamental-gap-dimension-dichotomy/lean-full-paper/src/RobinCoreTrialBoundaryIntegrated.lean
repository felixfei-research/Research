import RobinCoreTrialSurplus
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem core_trial_boundary_integrated (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β)
    {g:ℝ→ℝ} (hg:Continuous g)
    (hSupp:∀ x∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),g x=0)
    (hCont:Continuous (physicalCoreTrial K β hβ g))
    (u:H1 (alignedRobinRegion K))
    (hu:(H1Trace (alignedRobinCentered K) u:Point 2→ℝ)=ᵐ[surfaceMeasure (alignedRobinCentered K)] physicalCoreTrial K β hβ g) :
    β*‖H1Trace (alignedRobinCentered K) u‖^2≤
      β*(∫ x in Ioo (0:ℝ) 1,(physicalCoreTrial K β hβ g (alignedRoofMap K x))^2+
          (physicalCoreTrial K β hβ g (alignedFloorMap K x))^2)+
      (256*(1+π/2)^2*alignedThickness K/(alignedLocalizationRadius K β)^2)*(∫ x in Ioo (0:ℝ) 1,(g x)^2) := by
  let f:=physicalCoreTrial K β hβ g
  let C:=256*(1+π/2)^2*alignedThickness K/(alignedLocalizationRadius K β)^2
  let P (x:ℝ):=β*(f (alignedRoofMap K x))^2
  let Q (x:ℝ):=β*(f (alignedFloorMap K x))^2
  let R (x:ℝ):=sqrt (1+(deriv K.roof x)^2)*P x
  let S (x:ℝ):=sqrt (1+(deriv K.floor x)^2)*Q x
  have hC0:0≤C:=div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (aligned_thickness_spec K).2.1.le) (sq_nonneg _)
  have hF:Integrable (fun z=>f z^2) (alignedSurface K):=(surface_cont_memLp (alignedRobinCentered K) hCont).integrable_sq
  have hr : Integrable (fun z=>f z^2) (alignedRoofProjected K):=
    hF.mono_measure ((Measure.le_add_right le_rfl).trans (aligned_projected_le_surface K))
  have hl : Integrable (fun z=>f z^2) (alignedFloorProjected K):=
    hF.mono_measure ((Measure.le_add_left le_rfl).trans (aligned_projected_le_surface K))
  have hr' : Integrable (fun x=>f (alignedRoofMap K x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    hr.comp_aemeasurable (aligned_roof_map_measurable K).aemeasurable
  have hl' : Integrable (fun x=>f (alignedFloorMap K x)^2) (volume.restrict (Ioo (0:ℝ) 1)):=
    hl.comp_aemeasurable (aligned_floor_map_measurable K).aemeasurable
  have hP:IntegrableOn P (Ioo (0:ℝ) 1):=hr'.const_mul β
  have hQ:IntegrableOn Q (Ioo (0:ℝ) 1):=hl'.const_mul β
  have hG:IntegrableOn (fun x=>(g x)^2) (Ioo (0:ℝ) 1):=(hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hB:IntegrableOn (fun x=>P x+Q x+C*(g x)^2) (Ioo (0:ℝ) 1):=by simpa only [Pi.add_apply] using (hP.add hQ).add (hG.const_mul C)
  have hR0 (x:ℝ):0≤R x:=by dsimp [R,P];positivity
  have hS0 (x:ℝ):0≤S x:=by dsimp [S,Q];positivity
  have hUpper (x:ℝ) (hx:x∈Ioo (0:ℝ) 1):R x+S x≤P x+Q x+C*(g x)^2 := by
    have H:=core_trial_surplus_bound_pointwise K hβ hLarge hSupp hx
    unfold coreTrialSurfaceSurplus at H
    change β*((sqrt (1+(deriv K.roof x)^2)-1)*(f (alignedRoofMap K x))^2+
      (sqrt (1+(deriv K.floor x)^2)-1)*(f (alignedFloorMap K x))^2)≤C*(g x)^2 at H
    unfold R S P Q;linarith only [H]
  have hRI:IntegrableOn R (Ioo (0:ℝ) 1):=by
    apply hB.mono' ((Real.continuous_sqrt.measurable.comp (measurable_const.add ((measurable_deriv K.roof).pow_const 2))).aestronglyMeasurable.mul hP.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change ‖R x‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (hR0 x)]
    exact (le_add_of_nonneg_right (hS0 x)).trans (hUpper x hx)
  have hSI:IntegrableOn S (Ioo (0:ℝ) 1):=by
    apply hB.mono' ((Real.continuous_sqrt.measurable.comp (measurable_const.add ((measurable_deriv K.floor).pow_const 2))).aestronglyMeasurable.mul hQ.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change ‖S x‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (hS0 x)]
    exact (le_add_of_nonneg_left (hR0 x)).trans (hUpper x hx)
  have hI:=integral_mono_ae (hRI.add hSI) hB ((ae_restrict_mem measurableSet_Ioo).mono fun x hx=>hUpper x hx)
  change (∫ x in Ioo (0:ℝ) 1,R x+S x)≤_ at hI
  have hPQ : IntegrableOn (fun x=>P x+Q x) (Ioo (0:ℝ) 1):=hP.add hQ
  rw [integral_add hRI hSI,integral_add hPQ (hG.const_mul C),integral_add hP hQ,integral_const_mul] at hI
  have hT : ‖H1Trace (alignedRobinCentered K) u‖^2=∫ z,(f z)^2 ∂alignedSurface K := by
    rw [←show (Lp.memLp (H1Trace (alignedRobinCentered K) u)).toLp (H1Trace (alignedRobinCentered K) u)=H1Trace (alignedRobinCentered K) u from Lp.toLp_coeFn _ _,real_memLp_norm_sq_integral]
    exact integral_congr_ae (hu.mono fun _ h=>congrArg (fun t:ℝ=>t^2) h)
  have hZero (z:Point 2) (hz:euclideanX z∉Ioo (0:ℝ) 1):f z^2=0 := by
    have hX:euclideanX z∉Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ):=fun h=>hz
      (by have H:=core_physical_interval_trim K hβ h;have hr:=aligned_localization_radius_pos K hβ;exact ⟨by linarith [H.1],by linarith [H.2]⟩)
    simp [f,physicalCoreTrial,clampedModeTrial,hSupp _ hX]
  rw [hT,aligned_surface_coarea_local K (hCont.measurable.pow_const 2) hF hZero,mul_add,←integral_const_mul,←integral_const_mul,
    ←integral_const_mul]
  have heR : (fun x=>β*(sqrt (1+(deriv K.roof x)^2)*f (alignedRoofMap K x)^2))=R:=by funext x;unfold R P;ring
  have heS : (fun x=>β*(sqrt (1+(deriv K.floor x)^2)*f (alignedFloorMap K x)^2))=S:=by funext x;unfold S Q;ring
  rw [heR,heS]
  change _≤(∫ x in Ioo (0:ℝ) 1,β*(f (alignedRoofMap K x)^2+f (alignedFloorMap K x)^2))+_
  have hEq : (∫ x in Ioo (0:ℝ) 1,β*(f (alignedRoofMap K x)^2+f (alignedFloorMap K x)^2))=
    (∫ x in Ioo (0:ℝ) 1,P x)+(∫ x in Ioo (0:ℝ) 1,Q x):=by
    simp_rw [mul_add];exact integral_add hP hQ
  rw [hEq]
  simpa only [P,Q,C,integral_const_mul] using hI
#print axioms core_trial_boundary_integrated
end RobinFull
