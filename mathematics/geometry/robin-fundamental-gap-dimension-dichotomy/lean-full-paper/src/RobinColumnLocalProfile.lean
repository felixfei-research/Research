import RobinConvexColumnPhysical
import RobinLocalScalarPrimitive
import RobinConvexFiberPhysicalPoincare
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1100000
theorem bounded_limit_fiber_width_uniform (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    {a b : ℝ} (hI : Icc a b⊆Ioo (0:ℝ) 1) :
    ∃ c>0,∀ x∈Icc a b,c≤planarSliceIntegral K (fun _=>1) x := by
  let C:=boundedLimitColumn D K h
  by_cases hab : a≤b
  · have hW : ContinuousOn C.width (Icc a b):=by
      intro x hx
      exact ((C.roof_continuousAt (hI hx)).sub (C.floor_continuousAt (hI hx))).continuousWithinAt
    obtain ⟨x,hx,hMin⟩:= (isCompact_Icc : IsCompact (Icc a b)).exists_isMinOn ⟨a,le_rfl,hab⟩ hW
    have H:=bounded_limit_width D K h (hI hx)
    refine ⟨C.width x,H.2,fun y hy=>?_⟩
    rw [(bounded_limit_width D K h (hI hy)).1]
    exact hMin hy
  · exact ⟨1,zero_lt_one,fun x hx=>False.elim (hab (hx.1.trans hx.2))⟩
theorem bounded_limit_profile_locally_integrable (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    {f : Point 2→ℝ} (hf : Integrable f (BulkMeasure K.carrier)) (hm : Measurable f) :
    IntervalLocalIntegral (Ioo (0:ℝ) 1) (convexFiberMean K f) := by
  intro a b hI
  obtain ⟨c,hc,hB⟩:=bounded_limit_fiber_width_uniform D K h hI
  have H := (planar_slice_integrable K hf).integrableOn (s:=Icc a b)
  have hMe := (convex_fiber_mean_measurable K hm).aestronglyMeasurable (μ:=volume.restrict (Icc a b))
  apply (H.norm.const_mul c⁻¹).mono' hMe
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have hC := hB x hx
  have hP : 0<planarSliceIntegral K (fun _=>1) x:=hc.trans_le hC
  rw [Real.norm_eq_abs,convexFiberMean,abs_div,abs_of_pos hP]
  change |planarSliceIntegral K f x|/planarSliceIntegral K (fun _=>1) x≤c⁻¹*‖planarSliceIntegral K f x‖
  rw [Real.norm_eq_abs,mul_comm c⁻¹,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hc hC
theorem bounded_limit_profile_ae (D : ℕ→DiameterAlignedBody) (K : Region 2)
    (h : Tendsto (fun n=>hausdorffDist (closure (boundedThinRegion (D n)).carrier) (closure K.carrier)) atTop (𝓝 0))
    (u : H1 K) (hU : partialMap K.carrier 1 u.val=0) :
    H1Mass K u=ᵐ[BulkMeasure K.carrier] fun z=>convexFiberMean K (H1Mass K u) (euclideanX z) := by
  apply convex_vertical_zero_profile K (C:=2) (by norm_num) _ u hU
  intro x
  by_cases hN : (convexOpenFiber K x).Nonempty
  · have hS : convexOpenFiber K x⊆Icc (-1:ℝ) 1:=by
      intro y hy
      exact abs_le.mp ((bounded_thin_limit_box D K h).1 (planeCart x y) hy).2
    have h1 : sSup (convexOpenFiber K x)≤1:=csSup_le hN (fun y hy=>(hS hy).2)
    have h2 : -1≤sInf (convexOpenFiber K x):=le_csInf hN (fun y hy=>(hS hy).1)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hN]
    simp
#print axioms bounded_limit_fiber_width_uniform
#print axioms bounded_limit_profile_locally_integrable
#print axioms bounded_limit_profile_ae
end RobinFull
