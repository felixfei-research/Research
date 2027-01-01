import RobinActualTraceGraph

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 500000

def traceGraphPhysical (K : CenteredRegion dim) : H1TraceGraph K→L[ℝ] BulkGraph K.region.carrier :=
  (tracePhysical K).comp (H1TraceGraph K).subtypeL

theorem trace_graph_physical_antilip (K : CenteredRegion dim) :
    ∃ C : ℝ≥0, AntilipschitzWith C (traceGraphPhysical K) := by
  obtain ⟨A,B,hA,hB,hEst⟩ := trace_graph_interpolation K
  let C : ℝ≥0 := (1+2*A+B/2).toNNReal
  have hC : (1:ℝ)≤C := by change 1≤((1+2*A+B/2).toNNReal:ℝ); rw [Real.coe_toNNReal _ (by positivity)];linarith
  have H (u : H1TraceGraph K) : ‖u‖≤(C:ℝ)*‖traceGraphPhysical K u‖ := by
    have hT := hEst u (1/2) (by norm_num) le_rfl
    have hN := trace_graph_norm_sq K u.val
    have hP := bulk_graph_norm_sq K.region.carrier (tracePhysical K u.val)
    change ‖u‖^2=_ at hN
    have hM0 := sq_nonneg ‖massMap K.region.carrier (tracePhysical K u.val)‖
    have hG0 : 0≤∑ i : Fin dim, ‖partialMap K.region.carrier i (tracePhysical K u.val)‖^2 :=
      Finset.sum_nonneg fun _ _=>sq_nonneg _
    have hBnd : ‖u‖^2≤(C:ℝ)*‖traceGraphPhysical K u‖^2 := by
      rw [hN]
      change _ ≤ ((1+2*A+B/2).toNNReal:ℝ)*‖tracePhysical K u.val‖^2
      rw [Real.coe_toNNReal _ (by positivity),hP]
      nlinarith [mul_nonneg hA hG0,mul_nonneg hB hM0]
    apply le_of_sq_le_sq _ (by positivity)
    apply hBnd.trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith : (C:ℝ)≤(C:ℝ)^2) (sq_nonneg _)
  refine ⟨C,AntilipschitzWith.of_le_mul_dist ?_⟩
  intro u v
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact H (u-v)

theorem trace_graph_physical_closed (K : CenteredRegion dim) : IsClosed (range (traceGraphPhysical K)) := by
  obtain ⟨C,hC⟩ := trace_graph_physical_antilip K
  exact hC.isClosed_range (traceGraphPhysical K).uniformContinuous

theorem trace_graph_physical_injective (K : CenteredRegion dim) : Function.Injective (traceGraphPhysical K) := by
  obtain ⟨C,hC⟩ := trace_graph_physical_antilip K
  exact hC.injective

theorem trace_graph_physical_mem (K : CenteredRegion dim) (u : H1TraceGraph K) :
    traceGraphPhysical K u ∈ H1 K.region := by
  let S : Set (TraceGraph K) := (tracePhysical K)⁻¹' (H1 K.region : Set (BulkGraph K.region.carrier))
  have hS : IsClosed S := (Submodule.isClosed_topologicalClosure (smoothCore K.region)).preimage
    (tracePhysical K).continuous
  apply closure_minimal (s:=(traceSmoothCore K : Set (TraceGraph K))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  exact Submodule.le_topologicalClosure _ ⟨f,hf,rfl⟩

theorem trace_graph_physical_range (K : CenteredRegion dim) :
    range (traceGraphPhysical K) = (H1 K.region : Set (BulkGraph K.region.carrier)) := by
  apply Subset.antisymm
  · rintro _ ⟨u,rfl⟩
    exact trace_graph_physical_mem K u
  · apply closure_minimal (s:=(smoothCore K.region : Set (BulkGraph K.region.carrier))) _
      (trace_graph_physical_closed K)
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨⟨traceJet K f hf,Submodule.le_topologicalClosure _ ⟨f,hf,rfl⟩⟩,rfl⟩

def traceGraphEquiv (K : CenteredRegion dim) : H1TraceGraph K ≃L[ℝ] H1 K.region := by
  let F := (traceGraphPhysical K).codRestrict (H1 K.region) (trace_graph_physical_mem K)
  apply ContinuousLinearEquiv.ofBijective F
  · apply LinearMap.ker_eq_bot.mpr
    intro u v h
    exact trace_graph_physical_injective K (congrArg Subtype.val h)
  · apply LinearMap.range_eq_top.mpr
    intro v
    have hv : v.val∈range (traceGraphPhysical K) := by rw [trace_graph_physical_range]; exact v.property
    obtain ⟨u,hu⟩ := hv
    exact ⟨u,Subtype.ext hu⟩

def H1Trace (K : CenteredRegion dim) : H1 K.region →L[ℝ] TraceL2 K :=
  (traceValueMap K).comp ((H1TraceGraph K).subtypeL.comp (traceGraphEquiv K).symm.toContinuousLinearMap)

theorem H1_trace_interpolation (K : CenteredRegion dim) :
    ∃ A B : ℝ,0≤A ∧ 0≤B ∧ ∀ u : H1 K.region, ∀ δ : ℝ,0<δ→δ≤1/2→
      ‖H1Trace K u‖^2≤ (A/δ)*‖massMap K.region.carrier u.val‖^2+
      (B*δ)*(∑ i : Fin dim, ‖partialMap K.region.carrier i u.val‖^2) := by
  obtain ⟨A,B,hA,hB,hE⟩ := trace_graph_interpolation K
  refine ⟨A,B,hA,hB,fun u δ hδ hδ2=>?_⟩
  have H := hE ((traceGraphEquiv K).symm u) δ hδ hδ2
  have hp : tracePhysical K ((traceGraphEquiv K).symm u).val = u.val := by
    change ((traceGraphEquiv K) ((traceGraphEquiv K).symm u)).val=u.val
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [hp] at H
  exact H

#print axioms trace_graph_physical_range
#print axioms traceGraphEquiv
#print axioms H1_trace_interpolation
end RobinFull
