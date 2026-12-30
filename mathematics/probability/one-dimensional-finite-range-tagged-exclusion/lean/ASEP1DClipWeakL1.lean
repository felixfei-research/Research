import ASEP1DRealClipMoments
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1200000
def clipLp {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (n:ℕ) (u:Lp ℝ 2 μ):Lp ℝ 2 μ :=
  boundedTestLp μ (realClip (((n:ℝ)+1)^2) ∘ (u:α→ℝ)) ((realClip_measurable _).comp (Lp.stronglyMeasurable u).measurable) _ (fun x=>realClip_bound _ (by positivity) _)
theorem clipLp_ae {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (n:ℕ) (u:Lp ℝ 2 μ):
    ∀ᵐx ∂μ,clipLp μ n u x=realClip (((n:ℝ)+1)^2) (u x):=by
  unfold clipLp boundedTestLp
  exact MemLp.coeFn_toLp _
theorem clipLp_bound {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsProbabilityMeasure μ] (n:ℕ) (u:Lp ℝ 2 μ):
    ‖clipLp μ n u‖≤((n:ℝ)+1)^2:=by
  have h:=clipLp_ae μ n u
  have h' : ∀ᵐ x ∂μ, ‖clipLp μ n u x‖ ≤ ((n:ℝ)+1)^2:=by
    filter_upwards [h] with x hx
    rw [hx,Real.norm_eq_abs]
    exact realClip_bound _ (by positivity) _
  simpa [measureUnivNNReal,measure_univ] using Lp.norm_le_of_ae_bound (f:=clipLp μ n u) (by positivity) h'
theorem clipLp_tail {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ] (n:ℕ) (u:Lp ℝ 2 μ) (K:ℝ)
    (hK:(∫x,|u x|^(3/2:ℝ)∂μ)≤K):
    (∫x,|u x-clipLp μ n u x|∂μ)≤K/((n:ℝ)+1):=by
  have h:(∫x,|u x-clipLp μ n u x|∂μ)=∫x,|u x-realClip (((n:ℝ)+1)^2) (u x)|∂μ:=by
    apply integral_congr_ae
    filter_upwards [clipLp_ae μ n u] with x hx
    rw [hx]
  rw [h]
  exact (realClip_integral_tail μ u n).trans (div_le_div_of_nonneg_right hK (by positivity))
theorem weakL2_diff_L1lower {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    (U V:ℕ→Lp ℝ 2 μ) (u v:Lp ℝ 2 μ)
    (hU:∀w,Tendsto (fun n=>inner ℝ w (U n)) atTop (𝓝 (inner ℝ w u)))
    (hV:∀w,Tendsto (fun n=>inner ℝ w (V n)) atTop (𝓝 (inner ℝ w v)))
    (K:ℝ) (hK:∀n,(∫x,|U n x-V n x|∂μ)≤K):
    (∫x,|u x-v x|∂μ)≤K:=by
  have hW:∀w,Tendsto (fun n=>inner ℝ w (U n-V n)) atTop (𝓝 (inner ℝ w (u-v))) :=by
    intro w
    simpa only [inner_sub_right] using (hU w).sub (hV w)
  have E(a b:Lp ℝ 2 μ):(∫x,|(a-b) x|∂μ)=∫x,|a x-b x|∂μ:=by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub a b] with x hx
    rw [hx];rfl
  rw [←E]
  apply weakL2_L1lower μ _ _ hW K
  intro n
  rw [E]
  exact hK n
#print axioms clipLp_ae
#print axioms clipLp_bound
#print axioms clipLp_tail
#print axioms weakL2_diff_L1lower
end
end ASEP1D
