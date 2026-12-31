import EndoRoomCountSumActual
import EndoGlobalNormSum
open Set Filter MeasureTheory EndoJordan EndoSpray
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_modeScale {r E : ℝ} (hr : 0<r) (s t : Bool) :
    endoModeFinset 1 1 s t (E*r^2)=endoModeFinset r r s t E := by
  ext k
  rw [endo_modeFinset_mem (by norm_num) (by norm_num),endo_modeFinset_mem hr hr]
  have H : endoModeEigenvalue 1 1 s t k = r^2*endoModeEigenvalue r r s t k := by
    unfold endoModeEigenvalue
    simp only [endo_modeFreq_formula,div_one]
    field_simp [hr.ne'] <;> ring
  rw [H,mul_comm E, mul_le_mul_left (sq_pos_of_pos hr)]

theorem endo_passage_window_scaling {r E : ℝ} (hr : 0<r) :
    (windowSquareModes Real.pi (E*r^2)).card=(windowSquareModes (Real.pi/r) E).card := by
  have H := congrArg Finset.card (endo_passage_mode_finset (a:=1) (E:=E*r^2) (by norm_num))
  rw [Finset.card_map,div_one] at H
  have H' := congrArg Finset.card (endo_passage_mode_finset (a:=r) (E:=E) hr)
  rw [Finset.card_map] at H'
  rw [←H,endo_modeScale hr, H']

def endoTileMixedCount (D : ℝ) (q : ℕ) (E : ℝ) (k : TileId q) : ℕ :=
  endoMixedCount (endoTileWidth (printedBlockSignal q) k) 1 (E*(endoTileScale D q k)^2)
    (endoTileWindow D q (printedBlockSignal q) k)

theorem endo_tile_count_room_eq (D : ℝ) (q : ℕ) (E : ℝ) (k : RoomId q) :
    (endoTileMixedCount D q E (.inl k) : ℝ)=endoRoomMixedTerm D q E k := rfl

theorem endo_tile_count_passage_le (D : ℝ) (q : ℕ) (E : ℝ) (k : PassageId q) :
    (endoTileMixedCount D q E (.inr k):ℝ)≤passageMCount (passSide D q k) E := by
  have H := endo_passage_window_count_upper k (E*(passSide D q k)^2)
  rw [endo_passage_window_scaling (actual_passSide_pos D q k)] at H
  exact Nat.cast_le.mpr H

theorem endo_tile_count_room_summable {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) :
    Summable (fun k : RoomId q=>(endoTileMixedCount D q E (.inl k):ℝ)) :=
  (endo_room_mixed_count_sum hd hD q hE).1.congr (fun k=>(endo_tile_count_room_eq D q E k).symm)

theorem endo_tile_count_passage_summable {D : ℝ} (hd : 1<D) (q : ℕ) {E : ℝ} (hE : 0≤E) :
    Summable (fun k : PassageId q=>(endoTileMixedCount D q E (.inr k):ℝ)) := by
  have hP : Summable (fun k : PassageId q=>passageMCount (passSide D q k) E) :=
    (passage_error_sum D (by linarith : 0<D) q E hE true).1
  exact hP.of_nonneg_of_le (fun _=>Nat.cast_nonneg _) (endo_tile_count_passage_le D q E)

theorem endo_actual_tile_count_sum {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) :
    Summable (fun k : TileId q=>(endoTileMixedCount D q E k:ℝ)) ∧
    (∑' k : TileId q,(endoTileMixedCount D q E k:ℝ)) ≤
      mixedRoomCounts D (2*q) (endoPaperMixedCount D q) E+passageCounts D q true E := by
  let F : TileId q→ℝ := fun k=>endoTileMixedCount D q E k
  have hR : Summable (F ∘ Sum.inl) := endo_tile_count_room_summable hd hD q hE
  have hS : Summable (F ∘ Sum.inr) := endo_tile_count_passage_summable hd q hE
  have hs : Summable F := Summable.sum F hR hS
  refine ⟨hs,?_⟩
  change (∑' k,F k)≤_
  rw [Summable.tsum_sum hR hS]
  have Hroom : (∑' k : RoomId q,F (.inl k))=mixedRoomCounts D (2*q) (endoPaperMixedCount D q) E :=
    (tsum_congr (endo_tile_count_room_eq D q E)).trans (endo_room_mixed_count_sum hd hD q hE).2
  rw [Hroom]
  have hP : Summable (fun k : PassageId q=>passageMCount (passSide D q k) E) :=
    (passage_error_sum D (by linarith : 0<D) q E hE true).1
  exact add_le_add_left (hS.tsum_le_tsum (endo_tile_count_passage_le D q E) hP) _

theorem endo_tile_count_finite {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ) {E : ℝ} (hE : 0≤E) :
    {k : TileId q | endoTileMixedCount D q E k≠0}.Finite := by
  have H := (endo_actual_tile_count_sum hd hD q hE).1.tendsto_cofinite_zero
  have H' := H.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have HH : {k : TileId q | ¬ ((endoTileMixedCount D q E k:ℝ)<1)}.Finite := by
    exact Filter.eventually_cofinite.mp H'
  apply HH.subset
  intro k hk
  have h : 1≤endoTileMixedCount D q E k := Nat.one_le_iff_ne_zero.mpr hk
  exact not_lt_of_ge (by exact_mod_cast h)

#print axioms endo_actual_tile_count_sum
#print axioms endo_tile_count_finite
end EndoConnected
