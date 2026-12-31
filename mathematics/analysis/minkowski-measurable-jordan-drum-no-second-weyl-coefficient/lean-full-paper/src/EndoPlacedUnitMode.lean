import EndoLocalDirModeInner
open Set Filter MeasureTheory EndoJordan
open scoped Topology InnerProductSpace BigOperators
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1800000

def endoPlacedUnitMode (D : ℝ) (q : ℕ) (A : ℕ→Bool) (i : TileId q × (ℕ×ℕ)) : GradGraph :=
  (endoTileScale D q i.1)⁻¹ • endoPlacedMode D q A i.1 i.2

def endoPlacedEigenvalue (D : ℝ) (q : ℕ) (A : ℕ→Bool) (i : TileId q × (ℕ×ℕ)) : ℝ :=
  endoModeEigenvalue (endoTileWidth A i.1) 1 true true i.2 / (endoTileScale D q i.1)^2

theorem endo_placed_unit_mem (D : ℝ) (q : ℕ) (A : ℕ→Bool) (i : TileId q × (ℕ×ℕ)) :
    endoPlacedUnitMode D q A i∈endoDirichletGraph (assembledDomain D q A) := by
  apply Submodule.smul_mem
  exact Submodule.topologicalClosure_mono (Submodule.span_mono (physicalDirCore_mono (tileOpen_in_domain D q A i.1)))
    (endo_placed_mode_spec D q A i.1 i.2).1

theorem endo_placed_unit_inner (D : ℝ) (q : ℕ) (A : ℕ→Bool) (i j : TileId q × (ℕ×ℕ)) :
    ⟪(endoPlacedUnitMode D q A i).1,(endoPlacedUnitMode D q A j).1⟫_ℝ=(if i=j then 1 else 0) ∧
    ⟪(endoPlacedUnitMode D q A i).2,(endoPlacedUnitMode D q A j).2⟫_ℝ=(if i=j then endoPlacedEigenvalue D q A i else 0) := by
  classical
  rcases i with ⟨k,i⟩
  rcases j with ⟨l,j⟩
  let u:=endoPlacedMode D q A k i
  let v:=endoPlacedMode D q A l j
  have hu: u∈endoSupportGraph (tileOpen D q A k):=(endo_placed_mode_spec D q A k i).2.1
  have hv: v∈endoSupportGraph (tileOpen D q A l):=(endo_placed_mode_spec D q A l j).2.1
  by_cases H : k=l
  · subst l
    obtain ⟨hM,hG⟩:=endo_single_tile_inner D q A k u v hu hv
    dsimp only [u,v] at hM hG
    rw [(endo_placed_mode_spec D q A k i).2.2,(endo_placed_mode_spec D q A k j).2.2] at hM hG
    obtain ⟨h1,h2⟩:=endo_dir_mode_inner (endo_tile_width_pos A k) (by norm_num : (0:ℝ)<1) i j
    rw [h1] at hM
    rw [h2] at hG
    change ⟪(endoTileScale D q k)⁻¹ • u.1,(endoTileScale D q k)⁻¹ • v.1⟫_ℝ=_ ∧
      ⟪(endoTileScale D q k)⁻¹ • u.2,(endoTileScale D q k)⁻¹ • v.2⟫_ℝ=_
    simp only [real_inner_smul_left,real_inner_smul_right]
    change ⟪u.1,v.1⟫_ℝ=_ at hM
    change ⟪u.2,v.2⟫_ℝ=_ at hG
    rw [hM,hG]
    by_cases H : i=j
    · subst j
      simp [endoPlacedEigenvalue]
      constructor <;> field_simp [(endo_tile_scale_pos D q k).ne'] <;> ring
    · simp [H]
  · obtain ⟨hM,hG⟩:=endo_distinct_tile_inner D q A H u v hu hv
    change ⟪(endoTileScale D q k)⁻¹ • u.1,(endoTileScale D q l)⁻¹ • v.1⟫_ℝ=_ ∧
      ⟪(endoTileScale D q k)⁻¹ • u.2,(endoTileScale D q l)⁻¹ • v.2⟫_ℝ=_
    simp [real_inner_smul_left,real_inner_smul_right,hM,hG,H]

#print axioms endo_placed_unit_mem
#print axioms endo_placed_unit_inner
end EndoConnected
