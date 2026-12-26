import ScottInverseSmoothAllOrders

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators FourierTransform LinearPMap
variable {d:ℕ} {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
set_option maxHeartbeats 1500000

/-- Actual C∞ compactly-supported physical fields are graph-dense for
 every Cartesian component of the full free kinetic domain. -/
theorem smooth_compact_component_graph_dense (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain)
    {ε:ℝ}(hε:0<ε):
    ∃ G:Space d→H,∃ hC:ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G,∃ hS:HasCompactSupport G,
      ‖compactSmoothL2 G ((contDiff_infty.mp hC) 0) hS-(u:L)‖<ε ∧
      ‖compactComponentLp I G ((contDiff_infty.mp hC) 2) hS-componentOnFull I u‖<ε:=by
  have h1:=((tendsto_iff_norm_sub_tendsto_zero.mp (band_physical_l2 (u:L))).eventually
    (Iio_mem_nhds (show 0<ε/2 by linarith)))
  have h2:=((tendsto_iff_norm_sub_tendsto_zero.mp (band_component_l2 I u)).eventually
    (Iio_mem_nhds (show 0<ε/2 by linarith)))
  obtain ⟨m,hm1,hm2⟩:∃ m:ℕ,‖bandPhysicalL2 (u:L) m-(u:L)‖<ε/2 ∧
      ‖bandComponentLp I u m-componentOnFull I u‖<ε/2:=(h1.and h2).exists
  have h3:=((tendsto_iff_norm_sub_tendsto_zero.mp (band_cutoff_u_l2 (u:L) m)).eventually
    (Iio_mem_nhds (show 0<ε/2 by linarith)))
  have h4:=((tendsto_iff_norm_sub_tendsto_zero.mp (band_cutoff_component_l2 I u m)).eventually
    (Iio_mem_nhds (show 0<ε/2 by linarith)))
  obtain ⟨n,hn3,hn4⟩:∃ n:ℕ,
    ‖compactSmoothL2 (cutoffField (bandPhysical (u:L) m) n)
      ((cutoff_field_smooth _ (band_physical_smooth _ m) n).of_le (by norm_num)) (cutoff_field_support _ n)-bandPhysicalL2 (u:L) m‖<ε/2 ∧
    ‖compactComponentLp I (cutoffField (bandPhysical (u:L) m) n)
      (cutoff_field_smooth _ (band_physical_smooth _ m) n) (cutoff_field_support _ n)-bandComponentLp I u m‖<ε/2:=(h3.and h4).exists
  refine ⟨cutoffField (bandPhysical (u:L) m) n,cutoff_band_infty _ m n,cutoff_field_support _ n,?_⟩
  constructor
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (bandPhysicalL2 (u:L) m) _).trans_lt (by linarith)
  · exact (norm_sub_le_norm_sub_add_norm_sub _ (bandComponentLp I u m) _).trans_lt (by linarith)

structure SmoothCompactComponentGraphSeq (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain) where
  seq:ℕ→Space d→H
  smooth:∀ n,ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (seq n)
  compact:∀ n,HasCompactSupport (seq n)
  strongU:Tendsto (fun n=>compactSmoothL2 (seq n) ((contDiff_infty.mp (smooth n)) 0) (compact n)) atTop (𝓝 (u:L))
  strongComponent:Tendsto (fun n=>compactComponentLp I (seq n) ((contDiff_infty.mp (smooth n)) 2) (compact n)) atTop (𝓝 (componentOnFull I u))

/-- Explicit sequence existence by diagonal selection at reciprocal errors. -/
noncomputable def smooth_compact_component_graph_sequence (I:Finset (Fin d))(u:(actualFreeKinetic (d:=d) (H:=H)).domain):
    SmoothCompactComponentGraphSeq I u:=by
  have h(n:ℕ):∃ G:Space d→H,∃ hC:ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G,∃ hS:HasCompactSupport G,
    ‖compactSmoothL2 G ((contDiff_infty.mp hC) 0) hS-(u:L)‖<cutoffScale n ∧
    ‖compactComponentLp I G ((contDiff_infty.mp hC) 2) hS-componentOnFull I u‖<cutoffScale n:=
      smooth_compact_component_graph_dense I u (cutoff_scale_pos n)
  choose G hC hS hU hT using h
  have hzero:Tendsto cutoffScale atTop (𝓝 0):=by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine ⟨G,hC,hS,?_ ,?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hU n).le) hzero
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hT n).le) hzero

end
end ScottKinetic
#print axioms ScottKinetic.smooth_compact_component_graph_dense
#print axioms ScottKinetic.smooth_compact_component_graph_sequence
