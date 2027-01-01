import RobinAlignedSurfaceCoarea
import RobinSliceShiftLower
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology Interval ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 850000
theorem aligned_slice_func_eq (K : DiameterAlignedBody) (F : Point 2→ℝ) {x : ℝ}
    (hx : x∈Ioo (0:ℝ) 1) :
    planarSliceIntegral (alignedRobinRegion K) F x=∫ y in Ioo (K.floor x) (K.roof x), F (planeCart x y) := by
  unfold planarSliceIntegral
  have H : (fun y=>planarZeroFunc (alignedRobinRegion K) F (x,y))=
      (Ioo (K.floor x) (K.roof x)).indicator (fun y=>F (planeCart x y)) := by
    funext y
    unfold planarZeroFunc
    change (alignedRobinRegion K).carrier.indicator F (planeCart x y)=_
    by_cases hy : y∈Ioo (K.floor x) (K.roof x)
    · rw [indicator_of_mem (aligned_planar_mem.2 ⟨hx,hy⟩),indicator_of_mem hy]
    · rw [indicator_of_notMem (fun h=>hy (aligned_planar_mem.1 h).2),indicator_of_notMem hy]
  rw [H,integral_indicator measurableSet_Ioo]
theorem aligned_slice_func_outside (K : DiameterAlignedBody) (F : Point 2→ℝ) {x : ℝ}
    (hx : x∉Ioo (0:ℝ) 1) : planarSliceIntegral (alignedRobinRegion K) F x=0 := by
  unfold planarSliceIntegral
  have H : (fun y=>planarZeroFunc (alignedRobinRegion K) F (x,y))=0 := by
    funext y
    unfold planarZeroFunc
    change (alignedRobinRegion K).carrier.indicator F (planeCart x y)=0
    exact indicator_of_notMem (fun h=>hx (aligned_planar_mem.1 h).1) _
  rw [H]
  exact integral_zero _ _
theorem aligned_bulk_fubini (K : DiameterAlignedBody) {F : Point 2→ℝ}
    (hF : Integrable F (BulkMeasure (alignedRobinRegion K).carrier)) :
    (∫ z,F z ∂BulkMeasure (alignedRobinRegion K).carrier)=
      ∫ x in Ioo (0:ℝ) 1,∫ y in Ioo (K.floor x) (K.roof x), F (planeCart x y) := by
  rw [←planar_zero_func_integral]
  change (∫ z,planarZeroFunc (alignedRobinRegion K) F z ∂((volume:Measure ℝ).prod volume))=_
  rw [integral_prod _ (planar_zero_func_integrable _ hF),←integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  change planarSliceIntegral (alignedRobinRegion K) F x=_
  by_cases hx : x∈Ioo (0:ℝ) 1
  · rw [indicator_of_mem hx,aligned_slice_func_eq K F hx]
  · rw [indicator_of_notMem hx,aligned_slice_func_outside K F hx]
theorem aligned_slice_integrability (K : DiameterAlignedBody) {F : Point 2→ℝ}
    (hF : Integrable F (BulkMeasure (alignedRobinRegion K).carrier)) :
    Integrable (fun x=>∫ y in Ioo (K.floor x) (K.roof x), F (planeCart x y)) (volume.restrict (Ioo (0:ℝ) 1)) := by
  apply (planar_slice_integrable _ hF).integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact aligned_slice_func_eq K F hx
theorem aligned_slice_smooth (f : Point 2→ℝ) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    ContDiff ℝ 1 (fun y=>f (planeCart x y)) := by
  have H : (fun y=>planeCart x y)=fun y=>x•planeCart 1 0+y•planeCart 0 1 := by
    funext y
    ext i
    fin_cases i <;> simp [planeCart,PiLp.smul_apply]
  rw [show (fun y=>f (planeCart x y))=f∘(fun y=>planeCart x y) from rfl,H]
  exact hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
theorem aligned_slice_deriv (f : Point 2→ℝ) (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    deriv (fun t=>f (planeCart x t)) y=lineDeriv ℝ f (planeCart x y) (planeCart 0 1) :=
  (planar_vertical_lineDeriv hf x y).deriv
#print axioms aligned_slice_func_eq
#print axioms aligned_slice_func_outside
#print axioms aligned_bulk_fubini
#print axioms aligned_slice_integrability
#print axioms aligned_slice_smooth
#print axioms aligned_slice_deriv
end RobinFull
