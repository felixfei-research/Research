import EndoPlacedUnitMode
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000

theorem endo_placed_trial (D : ℝ) (q : ℕ) (A : ℕ→Bool) (E : ℝ) (d : ℕ)
    (f : Fin d→TileId q × (ℕ×ℕ)) (hf : Function.Injective f)
    (hE : ∀ i,endoPlacedEigenvalue D q A (f i)≤E) :
    TraceFormAdmissible (endoDirichletGraph (assembledDomain D q A)) E d := by
  classical
  let u:=endoPlacedUnitMode D q A ∘ f
  have hO : Orthonormal ℝ (fun i=>(u i).1) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (endo_placed_unit_inner D q A (f i) (f j)).1.trans (by simp [hf.eq_iff])
  refine ⟨u,fun i=>endo_placed_unit_mem D q A (f i),hO,fun c=>?_⟩
  rw [←real_inner_self_eq_norm_sq,sum_inner]
  simp_rw [inner_sum,real_inner_smul_left,real_inner_smul_right]
  have H (i j : Fin d) : ⟪(u i).2,(u j).2⟫_ℝ=if i=j then endoPlacedEigenvalue D q A (f i) else 0 :=
    (endo_placed_unit_inner D q A (f i) (f j)).2.trans (by simp [hf.eq_iff])
  simp_rw [H]
  calc
    _ = ∑ i,c i^2*endoPlacedEigenvalue D q A (f i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp;ring
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    _ ≤ ∑ i,c i^2*E := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hE i) (sq_nonneg _)
    _ = _ := by rw [←Finset.sum_mul];ring

def endoTileDirModes (D : ℝ) (q : ℕ) (E : ℝ) (k : TileId q) : Finset (ℕ×ℕ) :=
  endoModeFinset (endoTileWidth (printedBlockSignal q) k) 1 true true (E*(endoTileScale D q k)^2)

theorem endo_tile_dir_modes_le (D : ℝ) (q : ℕ) (E : ℝ) (k : TileId q) :
    (endoTileDirModes D q E k).card≤endoTileMixedCount D q E k := by
  apply (endo_mixed_count_exact (endo_tile_width_pos (printedBlockSignal q) k) (by norm_num) _ _).mpr
  obtain ⟨u,hO,hT,hE⟩:=(endo_rect_empty_admissible (endo_tile_width_pos (printedBlockSignal q) k) (by norm_num)
    (E:=E*(endoTileScale D q k)^2) (endoTileDirModes D q E k).card).mp le_rfl
  refine ⟨u,hO,fun i=>?_,hE⟩
  have h := hT i
  unfold TraceIn at h ⊢
  filter_upwards [h] with z hz
  exact fun _=>hz (by simp)

theorem endo_tile_dir_mode_energy (D : ℝ) (q : ℕ) (E : ℝ) (k : TileId q) (j : ℕ×ℕ)
    (hj : j∈endoTileDirModes D q E k) :
    endoPlacedEigenvalue D q (printedBlockSignal q) (k,j)≤E := by
  apply (div_le_iff₀ (sq_pos_of_pos (endo_tile_scale_pos D q k))).mpr
  exact (endo_modeFinset_mem (endo_tile_width_pos (printedBlockSignal q) k) (by norm_num) true true j).mp hj

#print axioms endo_placed_trial
#print axioms endo_tile_dir_modes_le
#print axioms endo_tile_dir_mode_energy
end EndoConnected
