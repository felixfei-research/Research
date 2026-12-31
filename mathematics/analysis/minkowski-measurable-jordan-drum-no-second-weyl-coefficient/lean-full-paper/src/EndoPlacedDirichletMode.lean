import EndoSingleTileNorm
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem endo_single_tile_global_bound (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q)
    (u : GradGraph) (hu : u∈endoSupportGraph (tileOpen D q A k)) :
    ‖u‖≤(endoTileScale D q k+1)*‖endoTilePullback D q A k u‖ := by
  obtain ⟨hM,hG⟩:=endo_single_tile_norms D q A k u hu
  have h1 : ‖u.1‖≤endoTileScale D q k*‖(endoTilePullback D q A k u).fst‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (endo_tile_scale_pos D q k).le (norm_nonneg _))).mp
    rw [mul_pow,hM]
  have h2 : ‖u.2‖≤‖(endoTilePullback D q A k u).snd‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hG.le
  have hF := WithLp.norm_fst_le _ (endoTilePullback D q A k u)
  have hS := WithLp.norm_snd_le _ (endoTilePullback D q A k u)
  change max ‖u.1‖ ‖u.2‖≤_
  exact max_le ((h1.trans (mul_le_mul_of_nonneg_left hF (endo_tile_scale_pos D q k).le)).trans (by nlinarith [norm_nonneg (endoTilePullback D q A k u)]))
    (h2.trans (hS.trans (by nlinarith [mul_nonneg (endo_tile_scale_pos D q k).le (norm_nonneg (endoTilePullback D q A k u))])))

theorem endo_placed_mode_exists (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (j : ℕ×ℕ) :
    ∃ v : GradGraph,v∈completedGraph (physicalDirCore (tileOpen D q A k)) ∧
      v∈endoSupportGraph (tileOpen D q A k) ∧
      endoTilePullback D q A k v=endoRectPhysicalMap (endoTileWidth A k) 1 (endoModeJet (endoTileWidth A k) 1 true true j).val := by
  let u:=endoTileSmoothJet D q A k j
  let L:=endoTilePullback D q A k
  let B:=completedGraph (physicalDirCore (tileOpen D q A k))
  let S:=endoSupportGraph (tileOpen D q A k)
  have hU (n : ℕ) : u n∈B :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (endo_tile_smooth_jet_core D q A k j n))
  have hS (n : ℕ) : u n∈S := endo_physical_core_support _ (endo_tileOpen_measurable D q A k)
    (endo_tile_smooth_jet_core D q A k j n)
  have hL : Tendsto (L ∘ u) atTop (𝓝 (endoRectPhysicalMap (endoTileWidth A k) 1 (endoModeJet (endoTileWidth A k) 1 true true j).val)) := by
    simp only [Function.comp_def,L,u,endo_tile_smooth_pullback]
    exact endo_cutMode_physical_convergence (endo_tile_width_pos A k) (by norm_num) j
  have hC := hL.cauchySeq
  have hC' : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let η:=ε/(endoTileScale D q k+1)
    have hη : 0<η := by dsimp [η];exact div_pos hε (by linarith [endo_tile_scale_pos D q k])
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hC η hη
    refine ⟨N,fun m hm n hn=>?_⟩
    have H := hN m hm n hn
    rw [dist_eq_norm] at H ⊢
    change ‖L (u m)-L (u n)‖<η at H
    rw [←map_sub] at H
    have H' := endo_single_tile_global_bound D q A k (u m-u n) (S.sub_mem (hS m) (hS n))
    apply H'.trans_lt
    change (endoTileScale D q k+1)*‖L (u m-u n)‖<ε
    calc
      _ < (endoTileScale D q k+1)*η := mul_lt_mul_of_pos_left H (by linarith [endo_tile_scale_pos D q k])
      _ = ε := by dsimp [η];field_simp [show endoTileScale D q k+1≠0 by linarith [endo_tile_scale_pos D q k]]
  obtain ⟨v,hv⟩:=cauchySeq_tendsto_of_complete hC'
  refine ⟨v,?_,?_,?_⟩
  · exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hv (Eventually.of_forall hU)
  · exact (endo_support_graph_closed _).mem_of_tendsto hv (Eventually.of_forall hS)
  · exact tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp hv) hL

def endoPlacedMode (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (j : ℕ×ℕ) : GradGraph :=
  Classical.choose (endo_placed_mode_exists D q A k j)

theorem endo_placed_mode_spec (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (j : ℕ×ℕ) :
    endoPlacedMode D q A k j∈completedGraph (physicalDirCore (tileOpen D q A k)) ∧
    endoPlacedMode D q A k j∈endoSupportGraph (tileOpen D q A k) ∧
    endoTilePullback D q A k (endoPlacedMode D q A k j)=
      endoRectPhysicalMap (endoTileWidth A k) 1 (endoModeJet (endoTileWidth A k) 1 true true j).val :=
  Classical.choose_spec (endo_placed_mode_exists D q A k j)

#print axioms endo_placed_mode_exists
#print axioms endo_placed_mode_spec
end EndoConnected
