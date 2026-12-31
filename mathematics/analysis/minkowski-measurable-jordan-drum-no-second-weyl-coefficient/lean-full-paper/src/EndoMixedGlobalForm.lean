import EndoActualTileTrace
import EndoSupportGraph
import EndoTileMeasureDecomposition
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def endoMixedGlobalForm (D : ℝ) (q : ℕ) (A : ℕ→Bool) : Submodule ℝ GradGraph :=
  endoSupportGraph (assembledDomain D q A) ⊓
  (⨅ k : TileId q, (endoPhysicalWindowForm (endoTileWidth A k) 1 (endoTileWindow D q A k)).comap (endoTilePullback D q A k).toLinearMap)

theorem endo_mixed_global_closed (D : ℝ) (q : ℕ) (A : ℕ→Bool) :
    IsClosed (endoMixedGlobalForm D q A : Set GradGraph) := by
  unfold endoMixedGlobalForm
  rw [Submodule.coe_inf,Submodule.coe_iInf]
  refine (endo_support_graph_closed _).inter (isClosed_iInter fun k=>?_ )
  exact (endo_physical_window_closed (endo_tile_width_pos A k) (by norm_num) _).preimage (endoTilePullback D q A k).continuous

theorem endo_mixed_global_core {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    physicalDirCore (assembledDomain D q A)⊆endoMixedGlobalForm D q A := by
  intro u hu
  refine ⟨endo_physical_core_support _ isOpen_interior.measurableSet hu,?_⟩
  apply (Submodule.mem_iInf _).mpr
  intro k
  exact endo_tile_core_in_window hd hD q hq A k u hu

theorem endo_completed_global_mixed {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) :
    completedGraph (physicalDirCore (assembledDomain D q A))≤endoMixedGlobalForm D q A :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (endo_mixed_global_core hd hD q hq A))
    (endo_mixed_global_closed _ _ _)

#print axioms endo_mixed_global_closed
#print axioms endo_mixed_global_core
#print axioms endo_completed_global_mixed
end EndoConnected
