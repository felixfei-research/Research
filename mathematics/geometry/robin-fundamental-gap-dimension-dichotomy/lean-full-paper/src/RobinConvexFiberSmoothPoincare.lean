import RobinConvexFiberVariance
import RobinSliceEnergySlope
import RobinAlignedPhysicalFiberLower
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Interval
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1250000
theorem convex_fiber_smooth_poincare (K : Region 2) (x : ℝ) {C : ℝ} (hC : 0<C)
    (hWidth : sSup (convexOpenFiber K x)-sInf (convexOpenFiber K x)≤C)
    {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f) :
    (Real.pi^2/C^2)*(∫ y in convexOpenFiber K x,(convexFiberRemainder K f (planeCart x y))^2)≤
      ∫ y in convexOpenFiber K x,(bulkPartial 1 f (planeCart x y))^2 := by
  let S:=convexOpenFiber K x
  by_cases hN : S.Nonempty
  · let l:=sInf S
    let r:=sSup S
    have hlr : l<r:=convex_fiber_width_pos K x hN
    have hEq : S=Ioo l r:=convex_open_fiber_eq K x
    have h:=slice_shift_lower hlr (show (0:ℝ)≤0 by rfl) (fun y=>f (planeCart x y)) (aligned_slice_smooth f hf x)
    have hMode : sliceShiftMode l r 0=(fun _=>1) := by funext y; simp [sliceShiftMode,sliceCosMode,evenRoot_zero]
    have hGround : sliceGroundEnergy l r 0=0 := by simp [sliceGroundEnergy,evenRoot_zero]
    have hGap:=slice_gap_energy_lower hlr (show (0:ℝ)≤0 by rfl)
    have hCoeff : sliceShiftCoeff l r 0 (fun y=>f (planeCart x y))=convexFiberMean K f x := by
      unfold sliceShiftCoeff sliceInner sliceMass convexFiberMean
      rw [hMode]
      simp only [mul_one,one_pow,convex_fiber_integral]
      change (∫ y in l..r,f (planeCart x y))/(∫ _ in l..r,(1:ℝ))=
        (∫ y in S,f (planeCart x y))/(∫ _ in S,(1:ℝ))
      rw [hEq,intervalIntegral.integral_of_le hlr.le,intervalIntegral.integral_of_le hlr.le,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    rw [hGround,zero_mul,zero_add,hCoeff,hMode] at h
    simp only [mul_one,sliceMass,sliceRobinForm,zero_mul,add_zero] at h
    rw [intervalIntegral.integral_of_le hlr.le,intervalIntegral.integral_of_le hlr.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at h
    have hD (y : ℝ) : deriv (fun t=>f (planeCart x t)) y=bulkPartial 1 f (planeCart x y) :=
      (aligned_slice_deriv f hf x y).trans (aligned_smooth_vertical_partial hf _)
    simp_rw [hD] at h
    have hR : (fun y=>convexFiberRemainder K f (planeCart x y))=fun y=>f (planeCart x y)-convexFiberMean K f x:=rfl
    change (Real.pi^2/C^2)*(∫ y in S,_)≤∫ y in S,_
    rw [hEq]
    simp only [convexFiberRemainder,planeCart_x]
    apply (mul_le_mul_of_nonneg_right ?_ (integral_nonneg (fun y=>sq_nonneg _))).trans h
    apply (div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (sub_pos.mpr hlr))
      (pow_le_pow_left₀ (sub_nonneg.mpr hlr.le) hWidth 2)).trans hGap
  · have hE : S=∅:=Set.not_nonempty_iff_eq_empty.mp hN
    change _*(∫ y in S,_)≤∫ y in S,_
    simp [hE]
#print axioms convex_fiber_smooth_poincare
end RobinFull
