import EndoPassageWindowLocalizationActual
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem endo_boundary_ae (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    ∀ᵐ z ∂endoBoundaryVolume a b, z∈(Icc 0 a ×ˢ Icc 0 b) \ (Ioo 0 a ×ˢ Ioo 0 b) := by
  unfold endoBoundaryVolume
  rw [ae_add_measure_iff,ae_add_measure_iff,ae_add_measure_iff]
  have H : MeasurableSet ((Icc 0 a ×ˢ Icc 0 b) \ (Ioo 0 a ×ˢ Ioo 0 b)) :=
    (measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Ioo.prod measurableSet_Ioo)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · unfold endoBoundaryVertical
    rw [ae_map_iff (f:=fun y : ℝ => ((0:ℝ),y)) (μ:=volume.restrict (Icc 0 b)) (p:=fun z=>z∈(Icc 0 a ×ˢ Icc 0 b) \ (Ioo 0 a ×ˢ Ioo 0 b)) (by fun_prop) H]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact ⟨⟨⟨le_rfl,ha.le⟩,hy⟩,fun h=>lt_irrefl _ h.1.1⟩
  · unfold endoBoundaryVertical
    rw [ae_map_iff (f:=fun y : ℝ => (a,y)) (μ:=volume.restrict (Icc 0 b)) (p:=fun z=>z∈(Icc 0 a ×ˢ Icc 0 b) \ (Ioo 0 a ×ˢ Ioo 0 b)) (by fun_prop) H]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact ⟨⟨⟨ha.le,le_rfl⟩,hy⟩,fun h=>lt_irrefl _ h.1.2⟩
  · unfold endoBoundaryHorizontal
    rw [ae_map_iff (f:=fun x : ℝ => (x,(0:ℝ))) (μ:=volume.restrict (Icc 0 a)) (p:=fun z=>z∈(Icc 0 a ×ˢ Icc 0 b) \ (Ioo 0 a ×ˢ Ioo 0 b)) (by fun_prop) H]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ⟨⟨hx,⟨le_rfl,hb.le⟩⟩,fun h=>lt_irrefl _ h.2.1⟩
  · unfold endoBoundaryHorizontal
    rw [ae_map_iff (f:=fun x : ℝ => (x,b)) (μ:=volume.restrict (Icc 0 a)) (p:=fun z=>z∈(Icc 0 a ×ˢ Icc 0 b) \ (Ioo 0 a ×ˢ Ioo 0 b)) (by fun_prop) H]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ⟨⟨hx,⟨hb.le,le_rfl⟩⟩,fun h=>lt_irrefl _ h.2.2⟩

theorem endo_tile_window_localization {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (k : TileId q) (z : Plane)
    (hz : z∈(Icc 0 (endoTileWidth A k) ×ˢ Icc 0 1) \ (Ioo 0 (endoTileWidth A k) ×ˢ Ioo 0 1))
    (hU : endoAffinePlacement (endoTileX D q A k) (endoTileY D q A k) (endoTileScale D q k) z∈assembledDomain D q A) :
    z∈endoTileWindow D q A k := by
  rcases k with k|k
  · exact endo_room_normalized_window_localization hd hD q hq A k z hz.1 hz.2 hU
  · exact endo_passage_normalized_window_localization hd hD q hq A k z hz.1 hz.2 hU

theorem endo_tile_core_in_window {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (k : TileId q)
    (u : GradGraph) (hu : u∈physicalDirCore (assembledDomain D q A)) :
    endoTilePullback D q A k u∈endoPhysicalWindowForm (endoTileWidth A k) 1 (endoTileWindow D q A k) := by
  obtain ⟨f,hf,hK,hs,h0,h1⟩:=hu
  let g := f ∘ endoAffinePlacement (endoTileX D q A k) (endoTileY D q A k) (endoTileScale D q k)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hg : ContDiff ℝ 1 g := hf1.comp (endo_affine_contDiff _ _ _)
  let v : endoRectH1 (endoTileWidth A k) 1 :=
    ⟨endoSmoothRectJet (endoTileWidth A k) 1 g hg,
      Submodule.le_topologicalClosure _ ⟨g,hg,rfl⟩⟩
  have hv : v∈endoWindowH1 (endoTileWidth A k) 1 (endoTileWindow D q A k) := by
    apply (endo_windowH1_mem (endo_tile_window_measurable D q A k) v).mpr
    change ∀ᵐ z ∂endoBoundaryVolume (endoTileWidth A k) 1,z∉endoTileWindow D q A k →
      ((endo_boundary_cont_memLp hg.continuous).toLp g) z=0
    filter_upwards [endo_boundary_ae (endoTileWidth A k) 1 (endo_tile_width_pos A k) (by norm_num),
      (endo_boundary_cont_memLp hg.continuous).coeFn_toLp] with z hz h
    intro hW
    rw [h]
    by_contra hn
    have H : endoAffinePlacement (endoTileX D q A k) (endoTileY D q A k) (endoTileScale D q k) z∈tsupport f :=
      subset_tsupport _ hn
    exact hW (endo_tile_window_localization hd hD q hq A k z hz (hs H))
  refine ⟨⟨v,hv⟩,?_⟩
  change endoRectPhysicalMap (endoTileWidth A k) 1 v.val=endoTilePullback D q A k u
  symm
  exact endo_affine_graph_pullback_core (endo_tile_scale_pos D q k) _ _ _ _ u f hf1 h0 h1

#print axioms endo_boundary_ae
#print axioms endo_tile_core_in_window
end EndoConnected
