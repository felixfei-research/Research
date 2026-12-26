import LondonActualNewtonGradientKernel

namespace LondonLower
noncomputable section
open MeasureTheory MeasureTheory.Measure Module Set Metric Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ:Measure E) [IsAddHaarMeasure μ]

/-- A genuine continuous gradient of a C¹ scalar test which vanishes
outside a ball is itself compactly supported, bounded and L¹. -/
theorem actual_london_compact_test_gradient (U:E→ℝ)(V:E→E)
    (hV:Continuous V)(hD:∀x,HasFDerivAt U (innerSL ℝ (V x)) x)
    {R:ℝ}(hR:0<R)(hSupp:∀x,R≤‖x‖→U x=0):
    (∀x,R+1≤‖x‖→V x=0) ∧ Integrable V μ ∧
      ∃B:ℝ,0≤B ∧ ∀x,‖V x‖≤B:=by
  have hZero(x:E)(hx:R+1≤‖x‖):V x=0:=by
    have H:(fun _ : E=>(0:ℝ))=ᶠ[𝓝 x] U:=by
      filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
      have hy':‖y-x‖<1:=by simpa [dist_eq_norm] using hy
      have hxy:‖x‖≤‖y-x‖+‖y‖:=by
        have H:=norm_sub_le y (y-x)
        simpa only [sub_sub_cancel, norm_sub_rev,add_comm] using H
      exact (hSupp y (by linarith only [hx,hy',hxy])).symm
    have H0:HasFDerivAt U (0:E→L[ℝ]ℝ) x:=(hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq H.symm
    have HE:(innerSL ℝ (V x))=0:=(hD x).unique H0
    have HI:inner ℝ (V x) (V x)=0:=by
      have H:=congrArg (fun T:E→L[ℝ]ℝ=>T (V x)) HE
      exact H
    rw [real_inner_self_eq_norm_sq] at HI
    exact norm_eq_zero.mp (by nlinarith only [HI,sq_nonneg ‖V x‖])
  let S:=closedBall (0:E) (R+1)
  have hS:MeasurableSet S:=measurableSet_closedBall
  have hSc:IsCompact S:=isCompact_closedBall _ _
  obtain ⟨B,hB⟩:=hSc.bddAbove_image hV.norm.continuousOn
  let C:=max 0 B
  have hC:∀x,‖V x‖≤C:=by
    intro x
    by_cases hx:x∈S
    · exact (hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · have H:R+1≤‖x‖:=by
        have hh:¬dist x (0:E)≤R+1:=fun h=>hx (mem_closedBall.mpr h)
        rw [dist_zero_right] at hh
        exact (lt_of_not_ge hh).le
      rw [hZero x H,norm_zero]
      exact le_max_left _ _
  have hInt:Integrable (S.indicator (fun _ :E=>C)) μ:=(integrable_indicator_iff hS).mpr
    (integrableOn_const measure_closedBall_lt_top.ne (by finiteness))
  have hI:Integrable V μ:=by
    apply hInt.mono' hV.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]
      exact hC x
    · have H:R+1≤‖x‖:=by
        have hh:¬dist x (0:E)≤R+1:=fun h=>hx (mem_closedBall.mpr h)
        rw [dist_zero_right] at hh
        exact (lt_of_not_ge hh).le
      rw [indicator_of_notMem hx,hZero x H,norm_zero]
  exact ⟨hZero,hI,C,le_max_left _ _,hC⟩

#print axioms actual_london_compact_test_gradient
end
end LondonLower
