import RobinConvexOpenFibers
import RobinAlignedSliceMeasurable
import RobinRealL2Projection
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology Interval
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1000000
theorem convex_fiber_zero_func (K : Region 2) (f : Point 2→ℝ) (x : ℝ) :
    (fun y=>planarZeroFunc K f (x,y))=(convexOpenFiber K x).indicator (fun y=>f (planeCart x y)) := by
  funext y
  change K.carrier.indicator f (planeCart x y)=_
  by_cases h : y∈convexOpenFiber K x
  · rw [indicator_of_mem (show planeCart x y∈K.carrier from h),indicator_of_mem h]
  · rw [indicator_of_notMem (show planeCart x y∉K.carrier from h),indicator_of_notMem h]
theorem convex_fiber_integral (K : Region 2) (f : Point 2→ℝ) (x : ℝ) :
    planarSliceIntegral K f x=∫ y in convexOpenFiber K x,f (planeCart x y) := by
  unfold planarSliceIntegral
  rw [convex_fiber_zero_func,integral_indicator (convex_open_fiber_open K x).measurableSet]
theorem planar_slice_measurable (K : Region 2) {f : Point 2→ℝ} (hf : Measurable f) :
    Measurable (planarSliceIntegral K f) := by
  unfold planarSliceIntegral
  exact (StronglyMeasurable.integral_prod_right (ν:=volume) (f:=fun x y=>planarZeroFunc K f (x,y))
    (((hf.indicator K.open_carrier.measurableSet).comp robinPlaneCLE.symm.continuous.measurable).stronglyMeasurable)).measurable
def convexFiberMean (K : Region 2) (f : Point 2→ℝ) (x : ℝ) :=
  planarSliceIntegral K f x / planarSliceIntegral K (fun _=>1) x
def convexFiberRemainder (K : Region 2) (f : Point 2→ℝ) (z : Point 2) :=
  f z-convexFiberMean K f (euclideanX z)
theorem convex_fiber_mean_measurable (K : Region 2) {f : Point 2→ℝ} (hf : Measurable f) :
    Measurable (convexFiberMean K f) :=
  (planar_slice_measurable K hf).div (planar_slice_measurable K measurable_const)
theorem convex_fiber_remainder_measurable (K : Region 2) {f : Point 2→ℝ} (hf : Measurable f) :
    Measurable (convexFiberRemainder K f) :=
  hf.sub ((convex_fiber_mean_measurable K hf).comp euclideanX_lipschitz.continuous.measurable)
theorem convex_fiber_l2_ae (K : Region 2) {f : Point 2→ℝ} (hm : Measurable f)
    (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    ∀ᵐ x ∂(volume:Measure ℝ),MemLp (fun y=>f (planeCart x y)) 2 (volume.restrict (convexOpenFiber K x)) := by
  have H := (planar_zero_func_integrable K hf.integrable_sq).prod_right_ae
  filter_upwards [H] with x hI
  rw [convex_fiber_zero_func K (fun z=>f z^2),integrable_indicator_iff (convex_open_fiber_open K x).measurableSet] at hI
  exact (memLp_two_iff_integrable_sq ((hm.comp (continuous_planeCart_y x).measurable).aestronglyMeasurable)).mpr hI
#print axioms convex_fiber_zero_func
#print axioms convex_fiber_integral
#print axioms planar_slice_measurable
#print axioms convex_fiber_mean_measurable
#print axioms convex_fiber_remainder_measurable
#print axioms convex_fiber_l2_ae
end RobinFull
