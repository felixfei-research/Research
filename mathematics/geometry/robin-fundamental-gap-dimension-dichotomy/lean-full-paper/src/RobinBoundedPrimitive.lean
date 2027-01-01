import RobinPlanarSliceFlux
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ContDiff
namespace RobinFull
set_option maxHeartbeats 600000
def robinPrimitive (f : ℝ→ℝ) (x : ℝ) : ℝ := ∫ t in 0..x,f t
theorem robin_primitive_deriv {f : ℝ→ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (robinPrimitive f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
theorem robin_primitive_C1 {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ 1 (robinPrimitive f) := by
  have H : ContDiff ℝ ∞ (robinPrimitive f) := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun x=>(robin_primitive_deriv hf.continuous x).differentiableAt,
      (show deriv (robinPrimitive f)=f from funext fun x=>(robin_primitive_deriv hf.continuous x).deriv).symm ▸ hf⟩
  exact H.of_le (by norm_num)

theorem robin_primitive_bound {f : ℝ→ℝ} (hf : Integrable f volume) (x : ℝ) :
    |robinPrimitive f x|≤∫ t,|f t| := by
  change ‖∫ t in 0..x,f t‖≤∫ t,‖f t‖
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_le_integral hf.norm (ae_of_all _ fun _=>norm_nonneg _))

theorem continuous_compact_abs_bound {f : ℝ→ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ,0≤C ∧ ∀ x,|f x|≤C := by
  obtain ⟨M,hM⟩:=hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0,le_max_right _ _,fun x=>?_⟩
  by_cases hx:x∈tsupport f
  · exact (hM x hx).trans (le_max_left _ _)
  · have hz:=notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds
    simp [hz]

#print axioms robin_primitive_deriv
#print axioms robin_primitive_C1
#print axioms robin_primitive_bound
#print axioms continuous_compact_abs_bound
end RobinFull
