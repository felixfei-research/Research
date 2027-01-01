import RobinCoreTrialAxialBound
import RobinAlignedGraphDiff
import RobinBoundedThinCoeffLimit
import RobinAlignedFiberIntegrated
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem core_trial_axial_integrated (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (hLarge:8≤(alignedLocalizationRadius K β)^2*alignedThreshold K β)
    {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g)
    (hZero:∀ x∉Ioo (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ),∀ᶠ t in 𝓝 x,g t=0)
    (u:H1 (alignedRobinRegion K))
    (hu:(partialMap (alignedRobinRegion K).carrier 0 u.val:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier]
      fun z=>lineDeriv ℝ (physicalCoreTrial K β hβ g) z (EuclideanSpace.single (0:Fin 2) 1)) :
    ‖partialMap (alignedRobinRegion K).carrier 0 u.val‖^2≤
      alignedThickness K*(2*(∫ x in Ioo (0:ℝ) 1,(deriv g x)^2)+
        2*(144*π/alignedLocalizationRadius K β)^2*(∫ x in Ioo (0:ℝ) 1,(g x)^2)) := by
  let J:=alignedRobinRegion K
  let I:=Icc (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let C:=2*(144*π/r)^2
  let q (x:ℝ):=2*(deriv g x)^2+C*(g x)^2
  have hq0 (x:ℝ):0≤q x:=by dsimp [q,C];positivity
  have hqC:Continuous q:=(continuous_const.mul ((hg.continuous_deriv le_rfl).pow 2)).add (continuous_const.mul (hg.continuous.pow 2))
  have hK := (ae_restrict_iff' measurableSet_Icc).mp
    (ae_diffAt_Icc_of_lipschitzOn (core_physical_frequency_lip K hβ hLarge))
  have hC := (ae_restrict_iff' measurableSet_Icc).mp
    (ae_diffAt_Icc_of_lipschitzOn (core_physical_midline_lip K hβ))
  have hAE : ∀ᵐ z ∂BulkMeasure J.carrier,(partialMap J.carrier 0 u.val z)^2≤q (euclideanX z) := by
    filter_upwards [hu,planar_axial_ae_global J hK,planar_axial_ae_global J hC,
      ae_restrict_mem J.open_carrier.measurableSet] with z hz hk hc hZ
    let x:=euclideanX z
    let y:=euclideanY z
    have hM:planeCart x y∈J.carrier:=by simpa only [x,y,planeCart_reconstruct] using hZ
    have hP:=aligned_planar_mem.mp hM
    rw [hz,←planeCart_reconstruct z]
    change (lineDeriv ℝ (physicalCoreTrial K β hβ g) (planeCart x y) (EuclideanSpace.single (0:Fin 2) 1))^2≤q x
    by_cases hX:x∈Ioo (corePhysicalLeft K β hβ) (corePhysicalRight K β hβ)
    · exact core_trial_axial_point_bound K hβ hLarge hX (Ioo_subset_Icc_self hP.2) (hg.differentiable le_rfl x)
        (hk (Ioo_subset_Icc_self hX)) (hc (Ioo_subset_Icc_self hX))
    · rw [physical_line_deriv_x]
      have H:=clamped_mode_derivative_zero_x (a:=corePhysicalLeft K β hβ) (b:=corePhysicalRight K β hβ)
        (k:=physicalCoreFrequency K β) (c:=physicalCoreMidline K) (y:=y) (hZero x hX)
      change HasDerivAt (fun t=>physicalCoreTrial K β hβ g (planeCart t y)) 0 x at H
      rw [H.deriv,zero_pow (by norm_num : (2:ℕ)≠0)]
      exact hq0 x
  have hInt : Integrable (fun z=>q (euclideanX z)) (BulkMeasure J.carrier):=
    ((cont_memLp_bounded_region J.compactClosure subset_closure J.open_carrier.measurableSet
       (hqC.comp euclideanX_lipschitz.continuous)):MemLp _ 2 _).integrable (by norm_num)
  have H:=integral_mono_ae (Lp.memLp (partialMap J.carrier 0 u.val)).integrable_sq hInt hAE
  rw [←real_memLp_norm_sq_integral (Lp.memLp (partialMap J.carrier 0 u.val)),Lp.toLp_coeFn,aligned_bulk_fubini K hInt] at H
  have hEq : (∫ x in Ioo (0:ℝ) 1,∫ y in Ioo (K.floor x) (K.roof x),q (euclideanX (planeCart x y)))=
      ∫ x in Ioo (0:ℝ) 1,K.width x*q x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    simp only [planeCart_x,integral_const,smul_eq_mul]
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (aligned_width_positive K hx).le)]
    rfl
  rw [hEq] at H
  have hInt1 : Integrable (fun x=>K.width x*q x) (volume.restrict (Ioo (0:ℝ) 1)):=by
    have H:=aligned_slice_integrability K hInt
    apply H.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [planeCart_x,integral_const,smul_eq_mul]
    rw [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr (aligned_width_positive K hx).le)]
    rfl
  have hIq : IntegrableOn q (Ioo (0:ℝ) 1):=hqC.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have HB:=integral_mono_ae hInt1 (hIq.const_mul e) (show ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),K.width x*q x≤e*q x from
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx=>mul_le_mul_of_nonneg_right ((aligned_thickness_spec K).2.2 x (Ioo_subset_Icc_self hx)) (hq0 x))
  rw [integral_const_mul] at HB
  have hI1:IntegrableOn (fun x=>(deriv g x)^2) (Ioo (0:ℝ) 1):=((hg.continuous_deriv le_rfl).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hI2:IntegrableOn (fun x=>(g x)^2) (Ioo (0:ℝ) 1):=(hg.continuous.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hSplit:(∫ x in Ioo (0:ℝ) 1,q x)=2*(∫ x in Ioo (0:ℝ) 1,(deriv g x)^2)+C*(∫ x in Ioo (0:ℝ) 1,(g x)^2):=by
    unfold q;rw [integral_add (hI1.const_mul 2) (hI2.const_mul C),integral_const_mul,integral_const_mul]
  rw [hSplit] at HB
  exact H.trans HB
#print axioms core_trial_axial_integrated
end RobinFull
