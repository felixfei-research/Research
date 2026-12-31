import EndoClosedLocalForm
import EndoPhysicalTilePullback
import EndoPassageExactModes
import EndoTileVolume
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def endoTileScale (D : ℝ) (q : ℕ) (k : TileId q) : ℝ :=
  match k with | .inl i=>radius D q i.1 | .inr i=>passSide D q i
def endoTileWidth {q : ℕ} (A : ℕ→Bool) (k : TileId q) : ℝ :=
  match k with | .inl i=>EndoConnected.roomWidth (endoRoomType (A i.1) i.2.2.val) | .inr _=>1
def endoTileX (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) : ℝ :=
  match k with | .inl i=>colX D q i.1 (A i.1) i.2.2.val | .inr i=>passX D q A i
def endoTileY (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) : ℝ :=
  match k with | .inl i=>rowY D q i.1 i.2.1.val | .inr i=>passY D q A i
def endoPassageWindow {q : ℕ} (k : PassageId q) : Set Plane :=
  match k.2 with
  | .inr (.inl _) => {z | z.2=0 ∨ z.2=1}
  | _ => {z | z.1=0 ∨ z.1=1}
def endoTileWindow (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) : Set Plane :=
  match k with
  | .inl i => endoNormalizedWindow D q (endoRoomType (A i.1) i.2.2.val) i.1
  | .inr i => endoPassageWindow i

theorem endo_tile_scale_pos (D : ℝ) (q : ℕ) (k : TileId q) : 0<endoTileScale D q k := by
  rcases k with k|k
  · exact radius_pos _ _ _
  · exact actual_passSide_pos _ _ _
theorem endo_tile_width_pos {q : ℕ} (A : ℕ→Bool) (k : TileId q) : 0<endoTileWidth A k := by
  rcases k with k|k
  · exact room_width_positive _
  · norm_num [endoTileWidth]
theorem endo_tile_window_measurable (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) :
    MeasurableSet (endoTileWindow D q A k) := by
  rcases k with k|⟨n,k⟩
  · exact endo_sideWindow_measurable measurableSet_Icc (measurableSet_Icc.union measurableSet_Icc)
  · rcases k with k|k|k
    · exact (measurable_fst (measurableSet_singleton 0)).union (measurable_fst (measurableSet_singleton 1))
    · exact (measurable_snd (measurableSet_singleton 0)).union (measurable_snd (measurableSet_singleton 1))
    · exact (measurable_fst (measurableSet_singleton 0)).union (measurable_fst (measurableSet_singleton 1))

theorem endo_tile_closed_rect (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) :
    tileClosed D q A k=rect (endoTileX D q A k) (endoTileY D q A k)
      (endoTileScale D q k*endoTileWidth A k) (endoTileScale D q k) := by
  rcases k with k|k
  · change closedRoomAt D q A k=rect _ _ (radius D q k.1 * EndoConnected.roomWidth (endoRoomType (A k.1) k.2.2.val)) _
    rw [endo_roomType_width];rfl
  · simp [tileClosed,closedPassAt,endoTileX,endoTileY,endoTileScale,endoTileWidth]

theorem endo_tile_open_rect (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) :
    tileOpen D q A k=openRect (endoTileX D q A k) (endoTileY D q A k)
      (endoTileScale D q k*endoTileWidth A k) (endoTileScale D q k) := by
  rw [tile_open_eq_interior,endo_tile_closed_rect,closed_rect_inner_eq]

def endoTilePullback (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) :
    GradGraph →L[ℝ] EndoRectPhysical (endoTileWidth A k) 1 :=
  endoAffineGraphPullback (endo_tile_scale_pos D q k) (endoTileX D q A k) (endoTileY D q A k) (endoTileWidth A k) 1

#print axioms endo_tile_closed_rect
#print axioms endo_tile_open_rect
#print axioms endo_tile_window_measurable
end EndoConnected
