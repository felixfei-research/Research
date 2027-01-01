import RobinRadialTraceNorm

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000

abbrev TraceL2 (K : CenteredRegion dim) := Lp ℝ 2 (surfaceMeasure K)
abbrev TraceGraph (K : CenteredRegion dim) := WithLp 2 (BulkGraph K.region.carrier × TraceL2 K)

def tracePhysical (K : CenteredRegion dim) : TraceGraph K →L[ℝ] BulkGraph K.region.carrier :=
  (ContinuousLinearMap.fst ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def traceValueMap (K : CenteredRegion dim) : TraceGraph K →L[ℝ] TraceL2 K :=
  (ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

def traceJet (K : CenteredRegion dim) (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) : TraceGraph K :=
  WithLp.toLp 2 (regionJet K.region f hf,(surface_cont_memLp K hf.continuous).toLp f)

theorem traceJet_zero (K : CenteredRegion dim) :
    traceJet K 0 contDiff_const = 0 := by
  simp [traceJet,regionJet_zero]

theorem traceJet_add (K : CenteredRegion dim) (f g : Point dim→ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    traceJet K (f+g) (hf.add hg) = traceJet K f hf+traceJet K g hg := by
  simp only [traceJet,←WithLp.toLp_add,Prod.mk_add_mk,←MemLp.toLp_add]
  rw [regionJet_add K.region f g hf hg]

theorem traceJet_smul (K : CenteredRegion dim) (a : ℝ) (f : Point dim→ℝ) (hf : ContDiff ℝ 1 f) :
    traceJet K (a • f) (hf.const_smul a) = a • traceJet K f hf := by
  simp only [traceJet,←WithLp.toLp_smul,Prod.smul_mk,←MemLp.toLp_const_smul]
  rw [regionJet_smul K.region a f hf]

def traceSmoothCore (K : CenteredRegion dim) : Submodule ℝ (TraceGraph K) where
  carrier := {u | ∃ f : Point dim→ℝ, ∃ hf : ContDiff ℝ 1 f, u = traceJet K f hf}
  zero_mem' := ⟨0,contDiff_const,(traceJet_zero K).symm⟩
  add_mem' := by
    rintro u v ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,hf.add hg,(traceJet_add K f g hf hg).symm⟩
  smul_mem' := by
    rintro a u ⟨f,hf,rfl⟩
    exact ⟨a • f,hf.const_smul a,(traceJet_smul K a f hf).symm⟩

def H1TraceGraph (K : CenteredRegion dim) : Submodule ℝ (TraceGraph K) :=
  (traceSmoothCore K).topologicalClosure

instance (K : CenteredRegion dim) : CompleteSpace (H1TraceGraph K) :=
  (Submodule.isClosed_topologicalClosure (traceSmoothCore K)).completeSpace_coe

theorem trace_graph_norm_sq (K : CenteredRegion dim) (u : TraceGraph K) :
    ‖u‖^2=‖tracePhysical K u‖^2+‖traceValueMap K u‖^2 := by
  rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq (tracePhysical K u),
    ←real_inner_self_eq_norm_sq (traceValueMap K u)]
  rfl

theorem trace_graph_interpolation (K : CenteredRegion dim) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧
      ∀ u : H1TraceGraph K, ∀ δ : ℝ,0<δ → δ≤1/2 →
        ‖traceValueMap K u.val‖^2 ≤
          (A/δ)*‖massMap K.region.carrier (tracePhysical K u.val)‖^2 +
          (B*δ)*(∑ i : Fin dim, ‖partialMap K.region.carrier i (tracePhysical K u.val)‖^2) := by
  obtain ⟨A,B,hA,hB,hEst⟩ := smooth_trace_interpolation K
  refine ⟨A,B,hA,hB,fun u δ hδ hδ2=>?_⟩
  let S : Set (TraceGraph K) := {v | ‖traceValueMap K v‖^2 ≤
    (A/δ)*‖massMap K.region.carrier (tracePhysical K v)‖^2 +
    (B*δ)*(∑ i : Fin dim, ‖partialMap K.region.carrier i (tracePhysical K v)‖^2)}
  have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal (s:=(traceSmoothCore K : Set (TraceGraph K))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  exact hEst f hf δ hδ hδ2

#print axioms traceJet_add
#print axioms traceJet_smul
#print axioms trace_graph_interpolation
end RobinFull
