import EndoGlobalSmoothCore
import EndoCutModeGraphConvergence
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def endoAffineInverse (x y r : ℝ) (z : Plane) : Plane := ((z.1-x)/r,(z.2-y)/r)

theorem endo_affine_inverse_left {r : ℝ} (hr : 0<r) (x y : ℝ) (z : Plane) :
    endoAffineInverse x y r (endoAffinePlacement x y r z)=z := by
  apply Prod.ext <;> dsimp [endoAffineInverse,endoAffinePlacement] <;> field_simp [hr.ne'] <;> ring
theorem endo_affine_inverse_right {r : ℝ} (hr : 0<r) (x y : ℝ) (z : Plane) :
    endoAffinePlacement x y r (endoAffineInverse x y r z)=z := by
  apply Prod.ext <;> dsimp [endoAffineInverse,endoAffinePlacement] <;> field_simp [hr.ne'] <;> ring

theorem endo_affine_inverse_smooth (x y r : ℝ) :
    ContDiff ℝ ((⊤:ENat):WithTop ENat) (endoAffineInverse x y r) := by
  unfold endoAffineInverse
  fun_prop

def endoTileCutFunction (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (j : ℕ×ℕ) (n : ℕ) : Plane→ℝ :=
  endoCutMode (endoTileWidth A k) 1 j n ∘ endoAffineInverse (endoTileX D q A k)
    (endoTileY D q A k) (endoTileScale D q k)

theorem endo_tile_cut_smooth (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (j : ℕ×ℕ) (n : ℕ) :
    ContDiff ℝ ((⊤:ENat):WithTop ENat) (endoTileCutFunction D q A k j n) :=
  (endo_cutMode_smooth _ _ _ _).comp (endo_affine_inverse_smooth _ _ _)

theorem endo_tile_cut_support (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (j : ℕ×ℕ) (n : ℕ) :
    tsupport (endoTileCutFunction D q A k j n)⊆tileOpen D q A k := by
  let f:=endoCutMode (endoTileWidth A k) 1 j n
  let g:=endoAffineInverse (endoTileX D q A k) (endoTileY D q A k) (endoTileScale D q k)
  have H : tsupport (f ∘ g)⊆g ⁻¹' tsupport f :=
    closure_minimal (fun z hz=>subset_tsupport _ hz) ((isClosed_tsupport f).preimage (endo_affine_inverse_smooth _ _ _).continuous)
  intro z hz
  have hh := endo_cutMode_support_open (endoTileWidth A k) 1 j n (H hz)
  have hp := endo_affine_openRect (x:=endoTileX D q A k) (y:=endoTileY D q A k) (r:=endoTileScale D q k) (a:=endoTileWidth A k) (b:=1)
    (endo_tile_scale_pos D q k) (g z)
  rw [endo_tile_open_rect]
  have h := hp.mpr hh
  rw [endo_affine_inverse_right (endo_tile_scale_pos D q k)] at h
  simpa only [mul_one] using h

theorem endo_tile_cut_compact (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (j : ℕ×ℕ) (n : ℕ) :
    HasCompactSupport (endoTileCutFunction D q A k j n) := by
  apply HasCompactSupport.of_support_subset_isCompact (K:=tileClosed D q A k)
  · rw [endo_tile_closed_rect]; exact isCompact_Icc.prod isCompact_Icc
  · intro z hz
    have H := endo_tile_cut_support D q A k j n (subset_tsupport _ hz)
    rw [tile_open_eq_interior] at H
    exact interior_subset H

def endoTileSmoothJet (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (j : ℕ×ℕ) (n : ℕ) : GradGraph :=
  endoGlobalSmoothJet (endoTileCutFunction D q A k j n) (endo_tile_cut_smooth D q A k j n)
    (endo_tile_cut_compact D q A k j n)

theorem endo_tile_smooth_jet_core (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (j : ℕ×ℕ) (n : ℕ) :
    endoTileSmoothJet D q A k j n∈physicalDirCore (tileOpen D q A k) :=
  endo_global_smooth_jet_core _ _ _ (endo_tile_cut_support _ _ _ _ _ _)

theorem endo_tile_smooth_pullback (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (j : ℕ×ℕ) (n : ℕ) :
    endoTilePullback D q A k (endoTileSmoothJet D q A k j n)=
      endoRectPhysicalMap (endoTileWidth A k) 1 (endoSmoothRectJet (endoTileWidth A k) 1
        (endoCutMode (endoTileWidth A k) 1 j n) ((endo_cutMode_smooth _ _ _ _).of_le (by simp))) := by
  let f:=endoTileCutFunction D q A k j n
  let hf : ContDiff ℝ 1 f := (endo_tile_cut_smooth D q A k j n).of_le (by simp)
  let u:=endoTileSmoothJet D q A k j n
  have ⟨h0,h1⟩:=endo_global_smooth_jet_ae f (endo_tile_cut_smooth D q A k j n) (endo_tile_cut_compact D q A k j n)
  have H := endo_affine_graph_pullback_core (endo_tile_scale_pos D q k) (endoTileX D q A k) (endoTileY D q A k) (endoTileWidth A k) 1 u f hf h0 h1
  change endoTilePullback D q A k u=_ at H
  have hEq : f ∘ endoAffinePlacement (endoTileX D q A k) (endoTileY D q A k) (endoTileScale D q k)=endoCutMode (endoTileWidth A k) 1 j n := by
    funext z
    simp only [f,endoTileCutFunction,Function.comp_apply,endo_affine_inverse_left (endo_tile_scale_pos D q k)]
  simpa only [hEq] using H

#print axioms endo_tile_cut_support
#print axioms endo_tile_smooth_jet_core
#print axioms endo_tile_smooth_pullback
end EndoConnected
