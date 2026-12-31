import EndoPlacedDirichletMode
import EndoActualCount
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

theorem endo_single_tile_inner (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q)
    (u v : GradGraph) (hu : u∈endoSupportGraph (tileOpen D q A k))
    (hv : v∈endoSupportGraph (tileOpen D q A k)) :
    ⟪u.1,v.1⟫_ℝ=(endoTileScale D q k)^2*⟪(endoTilePullback D q A k u).fst,(endoTilePullback D q A k v).fst⟫_ℝ ∧
      ⟪u.2,v.2⟫_ℝ=⟪(endoTilePullback D q A k u).snd,(endoTilePullback D q A k v).snd⟫_ℝ := by
  obtain ⟨M,G⟩:=endo_single_tile_norms D q A k u hu
  obtain ⟨M',G'⟩:=endo_single_tile_norms D q A k v hv
  obtain ⟨M'',G''⟩:=endo_single_tile_norms D q A k (u+v) (Submodule.add_mem _ hu hv)
  rw [map_add] at M'' G''
  change ‖u.1+v.1‖^2=(endoTileScale D q k)^2*‖(endoTilePullback D q A k u).fst+(endoTilePullback D q A k v).fst‖^2 at M''
  change ‖u.2+v.2‖^2=‖(endoTilePullback D q A k u).snd+(endoTilePullback D q A k v).snd‖^2 at G''
  rw [norm_add_sq_real,norm_add_sq_real,M,M'] at M''
  rw [norm_add_sq_real,norm_add_sq_real,G,G'] at G''
  exact ⟨by nlinarith only [M''],by linarith only [G'']⟩

theorem endo_distinct_tile_inner (D : ℝ) (q : ℕ) (A : ℕ→Bool) {k l : TileId q} (hne : k≠l)
    (u v : GradGraph) (hu : u∈endoSupportGraph (tileOpen D q A k))
    (hv : v∈endoSupportGraph (tileOpen D q A l)) :
    ⟪u.1,v.1⟫_ℝ=0 ∧ ⟪u.2,v.2⟫_ℝ=0 := by
  classical
  let S : Finset (TileId q) := {k,l}
  have hU := endo_support_graph_mono (endo_tileOpen_measurable D q A k) isOpen_interior.measurableSet
      (tileOpen_in_domain D q A k) hu
  have hV := endo_support_graph_mono (endo_tileOpen_measurable D q A l) isOpen_interior.measurableSet
      (tileOpen_in_domain D q A l) hv
  have H (j : TileId q) (hj : j∉S) : endoTilePullback D q A j (u+v)=0 := by
    rw [map_add,endo_other_tile_pullback_zero D q A (by simpa [S] using (fun h:k=j=>hj (by simp [S,h]))) u hu,
      endo_other_tile_pullback_zero D q A (by simpa [S] using (fun h:l=j=>hj (by simp [S,h]))) v hv,add_zero]
  have HK : endoTilePullback D q A k (u+v)=endoTilePullback D q A k u := by
    rw [map_add,endo_other_tile_pullback_zero D q A hne.symm v hv,add_zero]
  have HL : endoTilePullback D q A l (u+v)=endoTilePullback D q A l v := by
    rw [map_add,endo_other_tile_pullback_zero D q A hne u hu,zero_add]
  have HM:=endo_global_mass_sum D q A (u+v) (Submodule.add_mem _ hU hV)
  have HG:=endo_tile_grad_sq_sum D q A (u+v) (Submodule.add_mem _ hU hV)
  rw [tsum_eq_sum (s:=S) (fun j hj=>by rw [H j hj];simp)] at HM HG
  have hmem : k∉({l} : Finset (TileId q)) := by simpa using hne
  simp only [S,Finset.sum_insert hmem,Finset.sum_singleton,HK,HL] at HM HG
  obtain ⟨M,G⟩:=endo_single_tile_norms D q A k u hu
  obtain ⟨M',G'⟩:=endo_single_tile_norms D q A l v hv
  change ‖u.1+v.1‖^2=_ at HM
  change ‖u.2+v.2‖^2=_ at HG
  rw [←M,←M',norm_add_sq_real] at HM
  rw [←G,←G',norm_add_sq_real] at HG
  exact ⟨by linarith only [HM],by linarith only [HG]⟩

#print axioms endo_single_tile_inner
#print axioms endo_distinct_tile_inner
end EndoConnected
