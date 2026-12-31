import EndoRoomDirSumActual
open Set Filter MeasureTheory EndoJordan EndoSpray
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000

theorem endo_tile_dir_room_eq (D : ℝ) (q : ℕ) (E : ℝ) (k : RoomId q) :
    ((endoTileDirModes D q E (.inl k)).card:ℝ)=endoRoomDirTerm D q E k := by
  unfold endoTileDirModes endoRoomDirTerm endoTileScale endoTileWidth roomLower
  rw [endo_modeFinset_DD (room_width_positive _) (by norm_num),div_one,card_modes]

theorem endo_tile_dir_passage_eq (D : ℝ) (q : ℕ) (E : ℝ) (k : PassageId q) :
    ((endoTileDirModes D q E (.inr k)).card:ℝ)=passageDCount (passSide D q k) E := by
  unfold endoTileDirModes endoTileScale endoTileWidth passageDCount
  rw [endo_modeScale (actual_passSide_pos D q k),endo_modeFinset_DD (actual_passSide_pos D q k) (actual_passSide_pos D q k),card_modes]

theorem endo_tile_dir_sum {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) :
    (∑' k : TileId q,((endoTileDirModes D q E k).card:ℝ)) =
      paperCount D (2*q) (paperSignal (2*q)) E+passageCounts D q false E := by
  let F : TileId q→ℝ := fun k=>((endoTileDirModes D q E k).card:ℝ)
  have hR : Summable (F ∘ Sum.inl) := (endo_room_dir_count_sum hd hD q hE).1.congr
    (fun k=>(endo_tile_dir_room_eq D q E k).symm)
  have hP : Summable (F ∘ Sum.inr) := ((passage_error_sum D (by linarith : 0<D) q E hE false).1).congr
    (fun k=>(endo_tile_dir_passage_eq D q E k).symm)
  change (∑' k,F k)=_
  rw [Summable.tsum_sum hR hP]
  change (∑' k : RoomId q,F (.inl k))+(∑' k : PassageId q,F (.inr k))=_
  simp_rw [F,endo_tile_dir_room_eq,endo_tile_dir_passage_eq]
  rw [(endo_room_dir_count_sum hd hD q hE).2]
  rfl

theorem endo_actual_count_brackets {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) (hq : (D-1)/(2-D)<(q:ℝ))
    {E : ℝ} (hE : 0≤E) :
    paperCount D (2*q) (paperSignal (2*q)) E+passageCounts D q false E≤(endoActualCount hd hD q E:ℝ) ∧
    (endoActualCount hd hD q E:ℝ)≤mixedRoomCounts D (2*q) (endoPaperMixedCount D q) E+passageCounts D q true E := by
  exact ⟨(endo_tile_dir_sum hd hD q hE).symm ▸ endo_global_lower_count hd hD q hq hE,endo_actual_count_upper hd hD q hE⟩

#print axioms endo_tile_dir_sum
#print axioms endo_actual_count_brackets
end EndoConnected
