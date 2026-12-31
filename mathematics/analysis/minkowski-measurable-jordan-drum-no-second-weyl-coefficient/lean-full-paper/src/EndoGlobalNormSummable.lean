import EndoGlobalNormSum
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_global_tile_mass_summable (D : ℝ) (q : ℕ) (A : ℕ→Bool) (f : PlaneMass) :
    Summable (fun k : TileId q=>(endoTileScale D q k)^2*
      ‖endoAffinePullback (endo_tile_scale_pos D q k) (endoTileX D q A k) (endoTileY D q A k) (endoTileWidth A k) 1 f‖^2) := by
  simp_rw [endo_tile_pullback_mass_identity]
  have H : Integrable (fun z : Plane =>(f z)^2) ((volume : Measure Plane).restrict (assembledDomain D q A)) :=
    (Lp.memLp _).integrable_sq.integrableOn
  rw [endo_tile_measure_sum] at H
  exact (hasSum_integral_measure H).summable

theorem endo_global_tile_grad_summable (D : ℝ) (q : ℕ) (A : ℕ→Bool) (u : GradGraph) :
    Summable (fun k : TileId q=>‖(endoTilePullback D q A k u).snd‖^2) := by
  have H := (endo_global_tile_mass_summable D q A (endoGradComponent 0 u.2)).add
    (endo_global_tile_mass_summable D q A (endoGradComponent 1 u.2))
  apply H.congr
  intro k
  exact (endo_tile_grad_norm D q A k u.2).symm

#print axioms endo_global_tile_mass_summable
#print axioms endo_global_tile_grad_summable
end EndoConnected
