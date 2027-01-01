import RobinLocalPhysicalModeTrial
import RobinTrialLineReadout
import RobinCoreModeEndpointDecay
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem local_trial_vertical_derivative (K:DiameterAlignedBody) {β l r:ℝ} {g:ℝ→ℝ}
    (hSupp:∀ x∉Icc l r,g x=0)
    {x y:ℝ} (hx:x∈Ioo (0:ℝ) 1) (hy:y∈Ioo (K.floor x) (K.roof x)) :
    lineDeriv ℝ (localPhysicalTrial K β l r g) (planeCart x y) (EuclideanSpace.single (1:Fin 2) 1)=
      g x*deriv (sliceShiftMode (K.floor x) (K.roof x) β) y := by
  rw [physical_line_deriv_y,←((slice_shift_mode_smooth (K.floor x) (K.roof x) β).differentiable (by norm_num) y).hasDerivAt.const_mul (g x) |>.deriv]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
  exact local_physical_trial_value K hSupp hx (Ioo_subset_Icc_self ht)
theorem local_trial_axial_derivative (K:DiameterAlignedBody) {β l r:ℝ} {g:ℝ→ℝ}
    {x y:ℝ} (hx:x∈Ioo l r) (hy:y∈Icc (-1:ℝ) 1) (hg:DifferentiableAt ℝ g x)
    (hk:DifferentiableAt ℝ (physicalCoreFrequency K β) x)
    (hc:DifferentiableAt ℝ (physicalCoreMidline K) x) :
    lineDeriv ℝ (localPhysicalTrial K β l r g) (planeCart x y) (EuclideanSpace.single (0:Fin 2) 1)=
      deriv g x*cos (physicalCoreFrequency K β x*(y-physicalCoreMidline K x))-
      g x*sin (physicalCoreFrequency K β x*(y-physicalCoreMidline K x))*
        (deriv (physicalCoreFrequency K β) x*(y-physicalCoreMidline K x)-physicalCoreFrequency K β x*deriv (physicalCoreMidline K) x) := by
  rw [physical_line_deriv_x]
  exact (clamped_mode_hasDeriv_x hx hy hk.hasDerivAt hc.hasDerivAt hg.hasDerivAt).deriv
theorem local_trial_ground_memLp (K:DiameterAlignedBody) {β l r:ℝ} (hβ:0<β)
    (hW:∀ x∈Icc l r,1/2≤physicalCoreWidth K x)
    {g:ℝ→ℝ} (hSupp:∀ x∉Icc l r,g x=0) (hCont:Continuous (localPhysicalTrial K β l r g))
    {C:ℝ} (hC:0≤C) (hG:∀ x,|g x|≤C) :
    MemLp (fun z=>alignedFiberGround K β (euclideanX z)*localPhysicalTrial K β l r g z)
      2 (BulkMeasure (alignedRobinRegion K).carrier) := by
  let e:=alignedThickness K
  have he:0<e:=(aligned_thickness_spec K).2.1
  apply MemLp.of_bound (((aligned_fiber_ground_measurable K β).comp euclideanX_lipschitz.continuous.measurable).mul hCont.measurable).aestronglyMeasurable
    ((2*π/e)^2*C)
  filter_upwards [ae_restrict_mem (alignedRobinRegion K).open_carrier.measurableSet] with z hz
  let x:=euclideanX z
  let y:=euclideanY z
  have hZ:planeCart x y∈(alignedRobinRegion K).carrier:=by simpa only [x,y,planeCart_reconstruct] using hz
  obtain ⟨hx,hy⟩:=aligned_planar_mem.mp hZ
  by_cases hI:x∈Icc l r
  · have hFreq:=moving_frequency_abs (mul_pos hβ he) (hW x hI)
    have hF:0≤physicalCoreFrequency K β x ∧ physicalCoreFrequency K β x≤2*π/e:=⟨div_nonneg hFreq.1 he.le,div_le_div_of_nonneg_right hFreq.2 he.le⟩
    have hEq:alignedFiberGround K β x=(physicalCoreFrequency K β x)^2:=by
      unfold alignedFiberGround sliceGroundEnergy
      simp only [alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true]
      rw [core_physical_frequency_formula K β hx]
    have hB:|localPhysicalTrial K β l r g (planeCart x y)|≤C:=by
      rw [local_physical_trial_value K hSupp hx (Ioo_subset_Icc_self hy),abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hG x)
    change ‖alignedFiberGround K β x*localPhysicalTrial K β l r g z‖≤_
    rw [Real.norm_eq_abs,abs_mul,hEq,abs_of_nonneg (sq_nonneg _)]
    apply mul_le_mul (pow_le_pow_left₀ hF.1 hF.2 2) _ (abs_nonneg _) (sq_nonneg _)
    simpa only [x,y,planeCart_reconstruct] using hB
  · have H:localPhysicalTrial K β l r g z=0:=by
      unfold localPhysicalTrial clampedModeTrial
      rw [show g (euclideanX z)=0 from hSupp x hI,zero_mul]
    rw [H,mul_zero,norm_zero]
    positivity
#print axioms local_trial_vertical_derivative
#print axioms local_trial_axial_derivative
#print axioms local_trial_ground_memLp
end RobinFull
