import SteklovPhysicalTraceCoercivity
import SteklovActualFrontierFinite
import EndoBoundaryGraphEstimate
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal NNReal
namespace SharpSteklov

abbrev steklovInteriorVolume (K : DiameterAlignedBody) := (volume : Measure Plane).restrict (interior K.carrier)
abbrev steklovBoundaryVolume (K : DiameterAlignedBody) := (Measure.hausdorffMeasure (X:=Plane) 1).restrict (frontier K.carrier)

instance (K : DiameterAlignedBody) : IsFiniteMeasure (steklovInteriorVolume K) := ⟨by
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact (measure_mono interior_subset).trans_lt K.compact.measure_lt_top⟩

instance (K : DiameterAlignedBody) : IsFiniteMeasure (steklovBoundaryVolume K) := ⟨by
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact K.actual_frontier_hausdorff_measure_finite⟩

theorem steklov_cont_memLp_on {s K : Set Plane} (hc : IsCompact K) (hs : s ⊆ K)
    (hsM : MeasurableSet s) (μ : Measure Plane) [IsFiniteMeasure (μ.restrict s)]
    {u : Plane→ℝ} (hu : Continuous u) : MemLp u 2 (μ.restrict s) := by
  obtain ⟨M,hM⟩ := (hc.image hu).isBounded.exists_norm_le
  apply MemLp.of_bound hu.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem hsM] with z hz
  exact hM _ (mem_image_of_mem u (hs hz))

theorem steklov_bulk_cont_memLp (K : DiameterAlignedBody) {u : Plane→ℝ} (hu : Continuous u) :
    MemLp u 2 (steklovInteriorVolume K) :=
  steklov_cont_memLp_on K.compact interior_subset isOpen_interior.measurableSet _ hu

theorem steklov_trace_cont_memLp (K : DiameterAlignedBody) {u : Plane→ℝ} (hu : Continuous u) :
    MemLp u 2 (steklovBoundaryVolume K) := by
  apply steklov_cont_memLp_on K.compact _ isClosed_frontier.measurableSet _ hu
  simpa only [K.compact.isClosed.closure_eq] using (frontier_subset_closure (s:=K.carrier))

abbrev SteklovBulkL2 (K : DiameterAlignedBody) := Lp ℝ 2 (steklovInteriorVolume K)
abbrev SteklovTraceL2 (K : DiameterAlignedBody) := Lp ℝ 2 (steklovBoundaryVolume K)
abbrev SteklovGradL2 (K : DiameterAlignedBody) := WithLp 2 (SteklovBulkL2 K × SteklovBulkL2 K)
abbrev SteklovPhysicalL2 (K : DiameterAlignedBody) := WithLp 2 (SteklovBulkL2 K × SteklovGradL2 K)
abbrev SteklovGraph (K : DiameterAlignedBody) := WithLp 2 (SteklovPhysicalL2 K × SteklovTraceL2 K)

def steklovPhysicalMap (K : DiameterAlignedBody) : SteklovGraph K →L[ℝ] SteklovPhysicalL2 K :=
  (ContinuousLinearMap.fst ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
def steklovTraceMap (K : DiameterAlignedBody) : SteklovGraph K →L[ℝ] SteklovTraceL2 K :=
  (ContinuousLinearMap.snd ℝ _ _).comp (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
def steklovMassMap (K : DiameterAlignedBody) : SteklovGraph K →L[ℝ] SteklovBulkL2 K :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (steklovPhysicalMap K))
def steklovGradMap (K : DiameterAlignedBody) : SteklovGraph K →L[ℝ] SteklovGradL2 K :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (steklovPhysicalMap K))
def steklovDxMap (K : DiameterAlignedBody) : SteklovGraph K →L[ℝ] SteklovBulkL2 K :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (steklovGradMap K))
def steklovDyMap (K : DiameterAlignedBody) : SteklovGraph K →L[ℝ] SteklovBulkL2 K :=
  (ContinuousLinearMap.snd ℝ _ _).comp ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
    (steklovGradMap K))

def steklovPartial (i : Fin 2) (u : Plane→ℝ) (z : Plane) : ℝ :=
  fderiv ℝ u z (EuclideanSpace.single i (1:ℝ))

theorem steklov_partial_cont {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) (i : Fin 2) :
    Continuous (steklovPartial i u) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const

def steklovSmoothJet (K : DiameterAlignedBody) (u : Plane→ℝ) (hu : ContDiff ℝ 1 u) : SteklovGraph K :=
  WithLp.toLp 2 (WithLp.toLp 2
    ((steklov_bulk_cont_memLp K hu.continuous).toLp u,
    WithLp.toLp 2 ((steklov_bulk_cont_memLp K (steklov_partial_cont hu 0)).toLp (steklovPartial 0 u),
      (steklov_bulk_cont_memLp K (steklov_partial_cont hu 1)).toLp (steklovPartial 1 u))),
      (steklov_trace_cont_memLp K hu.continuous).toLp u)

theorem steklov_graph_norm_identity (K : DiameterAlignedBody) (u : SteklovGraph K) :
    ‖u‖^2 = ‖steklovMassMap K u‖^2+‖steklovDxMap K u‖^2+‖steklovDyMap K u‖^2+‖steklovTraceMap K u‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  change ⟪u,u⟫_ℝ = _
  rw [←real_inner_self_eq_norm_sq (steklovMassMap K u),←real_inner_self_eq_norm_sq (steklovDxMap K u),
    ←real_inner_self_eq_norm_sq (steklovDyMap K u),←real_inner_self_eq_norm_sq (steklovTraceMap K u)]
  change ⟪steklovMassMap K u,steklovMassMap K u⟫_ℝ+
    (⟪steklovDxMap K u,steklovDxMap K u⟫_ℝ+⟪steklovDyMap K u,steklovDyMap K u⟫_ℝ)+
      ⟪steklovTraceMap K u,steklovTraceMap K u⟫_ℝ=_
  ring
#print axioms steklov_bulk_cont_memLp
#print axioms steklov_trace_cont_memLp
#print axioms steklov_graph_norm_identity
end SharpSteklov
