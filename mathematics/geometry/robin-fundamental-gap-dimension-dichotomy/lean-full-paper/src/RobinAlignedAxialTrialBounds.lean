import RobinAlignedAxialTrial
import RobinAlignedSlopeBounds
noncomputable section
open Set Filter MeasureTheory Real
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem aligned_axial_mass_lower (K : DiameterAlignedBody) {g : ℝ→ℝ} (hg : Continuous g)
    (hS : ∀ x∉Icc (1/4:ℝ) (3/4),g x=0) :
    (alignedThickness K/4)*(∫ x in Ioo (0:ℝ) 1,g x^2)≤
      ∫ z,(alignedAxialFun g z)^2 ∂BulkMeasure (alignedRobinRegion K).carrier := by
  have hF : MemLp (alignedAxialFun g) 2 (BulkMeasure (alignedRobinRegion K).carrier) :=
    cont_memLp_bounded_region (alignedRobinRegion K).compactClosure subset_closure (alignedRobinRegion K).open_carrier.measurableSet
      (hg.comp euclideanX_lipschitz.continuous)
  have hI:=aligned_slice_integrability K hF.integrable_sq
  have hG : Integrable (fun x=>g x^2) (volume.restrict (Ioo (0:ℝ) 1)) :=
    (hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  change _≤∫ z,g (euclideanX z)^2 ∂BulkMeasure (alignedRobinRegion K).carrier
  rw [aligned_axial_bulk_readout K hg,←integral_const_mul]
  have hI' : Integrable (fun x=>K.width x*g x^2) (volume.restrict (Ioo (0:ℝ) 1)) := by
    apply hI.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change (∫ y in Ioo (K.floor x) (K.roof x),g x^2)=_
    rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (aligned_width_positive K hx).le),smul_eq_mul]
    rfl
  apply integral_mono_ae (hG.const_mul _) hI'
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  by_cases h : x∈Icc (1/4:ℝ) (3/4)
  · have H:=aligned_width_trim_bound K (by norm_num : (0:ℝ)<1/4) (show x∈Icc (1/4:ℝ) (1-1/4) from ⟨h.1,by linarith [h.2]⟩)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · rw [hS x h,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,mul_zero]
theorem aligned_axial_kinetic_upper (K : DiameterAlignedBody) {g : ℝ→ℝ} (hg : ContDiff ℝ 1 g) :
    (∫ x in Ioo (0:ℝ) 1,K.width x*(deriv g x)^2)≤
      alignedThickness K*(∫ x in Ioo (0:ℝ) 1,(deriv g x)^2) := by
  have hF : MemLp (alignedAxialFun (deriv g)) 2 (BulkMeasure (alignedRobinRegion K).carrier) :=
    cont_memLp_bounded_region (alignedRobinRegion K).compactClosure subset_closure (alignedRobinRegion K).open_carrier.measurableSet
      ((hg.continuous_deriv (by norm_num)).comp euclideanX_lipschitz.continuous)
  have hI:=aligned_slice_integrability K hF.integrable_sq
  have hG : Integrable (fun x=>(deriv g x)^2) (volume.restrict (Ioo (0:ℝ) 1)) :=
    ((hg.continuous_deriv (by norm_num)).pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [←integral_const_mul]
  have hI' : Integrable (fun x=>K.width x*(deriv g x)^2) (volume.restrict (Ioo (0:ℝ) 1)) := by
    apply hI.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change (∫ y in Ioo (K.floor x) (K.roof x),(deriv g x)^2)=_
    rw [integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (aligned_width_positive K hx).le),smul_eq_mul]
    rfl
  apply integral_mono_ae hI' (hG.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_le_mul_of_nonneg_right ((aligned_thickness_spec K).2.2 x ⟨hx.1.le,hx.2.le⟩) (sq_nonneg _)
theorem aligned_surface_factor_bound {d : ℝ} (h : |d|≤8) : Real.sqrt (1+d^2)≤9 := by
  have H : d^2≤8^2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : 0≤(9:ℝ))).mp
  rw [Real.sq_sqrt (by positivity)]
  linarith
theorem aligned_axial_surface_upper (K : DiameterAlignedBody) {g : ℝ→ℝ} (hg : Continuous g)
    (hS : ∀ x∉Icc (1/4:ℝ) (3/4),g x=0) :
    (∫ z,(alignedAxialFun g z)^2 ∂alignedSurface K)≤18*(∫ x in Ioo (0:ℝ) 1,g x^2) := by
  rw [aligned_axial_surface_readout K hg (fun x hx=>hS x (fun h=>hx ⟨by linarith [h.1],by linarith [h.2]⟩))]
  have hG : Integrable (fun x=>g x^2) (volume.restrict (Ioo (0:ℝ) 1)) :=
    (hg.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hB (f : ℝ→ℝ) (hm : Measurable f)
      (h : ∀ x∈Icc (1/4:ℝ) (3/4),0≤f x ∧ f x≤9) :
      (∫ x in Ioo (0:ℝ) 1,f x*g x^2)≤9*(∫ x in Ioo (0:ℝ) 1,g x^2) := by
    have hI : Integrable (fun x=>f x*g x^2) (volume.restrict (Ioo (0:ℝ) 1)) := by
      apply (hG.const_mul 9).mono' (hm.aestronglyMeasurable.mul ((hg.measurable.pow_const 2).aestronglyMeasurable))
      apply ae_of_all
      intro x
      change ‖f x*g x^2‖≤9*g x^2
      by_cases hx : x∈Icc (1/4:ℝ) (3/4)
      · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (h x hx).1 (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (h x hx).2 (sq_nonneg _)
      · rw [hS x hx,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,mul_zero,norm_zero]
    rw [←integral_const_mul]
    apply integral_mono_ae hI (hG.const_mul _)
    apply ae_of_all
    intro x
    change f x*g x^2≤9*g x^2
    by_cases hx : x∈Icc (1/4:ℝ) (3/4)
    · exact mul_le_mul_of_nonneg_right (h x hx).2 (sq_nonneg _)
    · rw [hS x hx,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero,mul_zero]
  have hBound (x : ℝ) (hx : x∈Icc (1/4:ℝ) (3/4)) :
      |deriv K.roof x|≤8 ∧ |deriv K.floor x|≤8 := by
    have H:=aligned_roof_floor_slope_bound K (by norm_num : (0:ℝ)<1/8)
      (show x∈Ioo (1/8:ℝ) (1-1/8) from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    have he:=aligned_thickness_le_one K
    constructor <;> linarith [H.1,H.2]
  have hR := hB (fun x=>Real.sqrt (1+(deriv K.roof x)^2))
    (Real.continuous_sqrt.measurable.comp (measurable_const.add ((measurable_deriv K.roof).pow_const 2)))
    (fun x hx=>⟨Real.sqrt_nonneg _,aligned_surface_factor_bound (hBound x hx).1⟩)
  have hF := hB (fun x=>Real.sqrt (1+(deriv K.floor x)^2))
    (Real.continuous_sqrt.measurable.comp (measurable_const.add ((measurable_deriv K.floor).pow_const 2)))
    (fun x hx=>⟨Real.sqrt_nonneg _,aligned_surface_factor_bound (hBound x hx).2⟩)
  linarith
#print axioms aligned_axial_mass_lower
#print axioms aligned_axial_kinetic_upper
#print axioms aligned_surface_factor_bound
#print axioms aligned_axial_surface_upper
end RobinFull
