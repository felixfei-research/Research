import IwaniecActualPeriodicPerturbationEstimate

/-! Strong L² convergence of the genuine probability averages whenever
their supports shrink to the identity. This supplies the actual
mollifier approximation, not an assumed convergence of cutoff tests. -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal RealInnerProductSpace
namespace IwaniecMartin
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩
attribute [local instance] Real.fact_zero_lt_one
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "μ" => actualTorusHaar d

theorem actualTorusShift_zero (v : H2 μ E) :
    actualTorusShift (0:ActualTorus d) v=v := by
  apply Lp.ext
  filter_upwards [actualTorusShift_rep (0:ActualTorus d) v] with x hx
  simpa using hx

theorem actualPeriodicAverage_error_bound (ν : Measure (ActualTorus d)) [IsProbabilityMeasure ν]
    (v : H2 μ E) (B : ℝ) (hB : ∀ᵐ y ∂ν,‖actualTorusShift y v-v‖≤B) :
    ‖actualPeriodicAverage ν v-v‖≤B := by
  have hInt := (actualTorusShift_integrable_orbit ν v).sub (integrable_const v)
  have hEq : (∫ y,actualTorusShift y v-v ∂ν)=actualPeriodicAverage ν v-v := by
    rw [integral_sub (actualTorusShift_integrable_orbit ν v) (integrable_const v)]
    simp [actualPeriodicAverage]
  rw [←hEq]
  have h := norm_integral_le_of_norm_le_const hB
  simpa using h

theorem actualPeriodicApproximateIdentity_L2
    (ν : ℕ→Measure (ActualTorus d)) [∀ k,IsProbabilityMeasure (ν k)]
    (hSupport : ∀ s : Set (ActualTorus d),s∈𝓝 (0:ActualTorus d)→
      ∀ᶠ k in atTop,∀ᵐ y ∂(ν k),y∈s) (v : H2 μ E) :
    Tendsto (fun k=>actualPeriodicAverage (ν k) v) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let s : Set (ActualTorus d) := {y | ‖actualTorusShift y v-v‖ < ε/2}
  have hs : s∈𝓝 (0:ActualTorus d) := by
    have hc : Continuous (fun y=>‖actualTorusShift y v-v‖) :=
      ((actualTorusShift_continuous_orbit v).sub continuous_const).norm
    have hh : Iio (ε/2)∈𝓝 ‖actualTorusShift (0:ActualTorus d) v-v‖ := by
      rw [actualTorusShift_zero,sub_self,norm_zero]
      exact Iio_mem_nhds (by positivity)
    exact (hc.continuousAt (x:=(0:ActualTorus d))).preimage_mem_nhds hh
  filter_upwards [hSupport s hs] with k hk
  have hbound : ∀ᵐ y ∂(ν k),‖actualTorusShift y v-v‖≤ε/2 := by
    filter_upwards [hk] with y hy
    exact hy.le
  rw [dist_eq_norm]
  exact (actualPeriodicAverage_error_bound (ν k) v _ hbound).trans_lt (by linarith)

#print axioms IwaniecMartin.actualTorusShift_zero
#print axioms IwaniecMartin.actualPeriodicAverage_error_bound
#print axioms IwaniecMartin.actualPeriodicApproximateIdentity_L2
end IwaniecMartin

