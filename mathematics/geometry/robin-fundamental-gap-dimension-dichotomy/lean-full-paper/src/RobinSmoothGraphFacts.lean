import RobinInfiniteDimension
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000

theorem H1_smooth_partial_ae (K : Region dim) (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) (i : Fin dim) :
    (fun x=>partialMap K.carrier i (H1SmoothValue K f hf).val x) =ᵐ[BulkMeasure K.carrier] bulkPartial i f :=
  (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet (partial_continuous hf i)).coeFn_toLp

theorem H1_smooth_trace_ae (K : CenteredRegion dim) (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) :
    (fun x=>H1Trace K (H1SmoothValue K.region f hf) x) =ᵐ[surfaceMeasure K] f := by
  let t : H1TraceGraph K := ⟨traceJet K f hf,Submodule.le_topologicalClosure _ ⟨f,hf,rfl⟩⟩
  have ht : traceGraphEquiv K t = H1SmoothValue K.region f hf := rfl
  have he : (traceGraphEquiv K).symm (H1SmoothValue K.region f hf)=t := by
    rw [←ht,ContinuousLinearEquiv.symm_apply_apply]
  change (fun x=>traceValueMap K ((traceGraphEquiv K).symm (H1SmoothValue K.region f hf)).val x)=ᵐ[_] f
  rw [he]
  exact (surface_cont_memLp K hf.continuous).coeFn_toLp

theorem H1_smooth_dense_sequence (K : Region dim) (u : H1 K) :
    ∃ f : ℕ→Point dim→ℝ,∃ hf : ∀ n,ContDiff ℝ 1 (f n),
      Tendsto (fun n=>H1SmoothValue K (f n) (hf n)) atTop (𝓝 u) := by
  obtain ⟨w,hw,hlim⟩:=mem_closure_iff_seq_limit.mp u.property
  have H (n : ℕ) : ∃ f : Point dim→ℝ, ∃ hf : ContDiff ℝ 1 f,w n=regionJet K f hf := hw n
  choose f hf he using H
  refine ⟨f,hf,?_⟩
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun n=>regionJet K (f n) (hf n)) atTop (𝓝 u.val)
  simpa only [←he] using hlim

#print axioms H1_smooth_partial_ae
#print axioms H1_smooth_trace_ae
#print axioms H1_smooth_dense_sequence
end RobinFull
