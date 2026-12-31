import EndoTileData
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem endo_tile_union_ae (D : ℝ) (q : ℕ) (A : ℕ→Bool) :
    assembledDomain D q A =ᵐ[(volume : Measure Plane)] (⋃ i : TileId q,tileOpen D q A i) := by
  let T := ⋃ i : TileId q,tileOpen D q A i
  let B := {terminalPoint D q} ∪ ⋃ i : TileId q,tileClosed D q A i \ tileOpen D q A i
  have hB : volume B=0 := measure_union_null (measure_singleton _) (measure_iUnion_null fun i=>tile_boundary_null D q A i)
  have hT : T⊆assembledDomain D q A := iUnion_subset (tileOpen_in_domain D q A)
  have h : assembledDomain D q A⊆T∪B := by
    intro z hz
    have hh : z∈assembledClosed D q A := interior_subset hz
    rw [actual_all_closed_tiles] at hh
    rcases hh with hp|(hr|hp)
    · exact Or.inr (Or.inl hp)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hr
      by_cases ht : z∈tileOpen D q A (.inl i)
      · exact Or.inl (mem_iUnion.mpr ⟨.inl i,ht⟩)
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨.inl i,hi,ht⟩))
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hp
      by_cases ht : z∈tileOpen D q A (.inr i)
      · exact Or.inl (mem_iUnion.mpr ⟨.inr i,ht⟩)
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨.inr i,hi,ht⟩))
  have hA : ∀ᵐ z ∂(volume : Measure Plane), z∉B := by rw [ae_iff]; simpa only [not_not] using hB
  filter_upwards [hA] with z hz
  exact propext ⟨fun hz' => (h hz').resolve_right hz,fun h=>hT h⟩

theorem endo_tile_measure_sum (D : ℝ) (q : ℕ) (A : ℕ→Bool) :
    (volume : Measure Plane).restrict (assembledDomain D q A)=
      Measure.sum (fun i : TileId q=> (volume : Measure Plane).restrict (tileOpen D q A i)) := by
  rw [Measure.restrict_congr_set (endo_tile_union_ae D q A)]
  exact Measure.restrict_iUnion (tileOpen_pairwise D q A) (fun i=>by rw [tile_open_eq_interior];exact isOpen_interior.measurableSet)

theorem endo_tile_closed_measure_eq (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) :
    (volume : Measure Plane).restrict (tileClosed D q A k)=volume.restrict (tileOpen D q A k) := by
  apply Measure.restrict_congr_set
  have hA : ∀ᵐ z ∂(volume : Measure Plane), z∉tileClosed D q A k \ tileOpen D q A k := by
    rw [ae_iff]; simpa only [not_not] using tile_boundary_null D q A k
  filter_upwards [hA] with z hz
  have hsub : tileOpen D q A k⊆tileClosed D q A k := by rw [tile_open_eq_interior];exact interior_subset
  exact propext ⟨fun h=>by by_contra H; exact hz ⟨h,H⟩,fun h=>hsub h⟩

theorem endo_tile_pullback_mass_identity (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) (f : PlaneMass) :
    (endoTileScale D q k)^2 *
      ‖endoAffinePullback (endo_tile_scale_pos D q k) (endoTileX D q A k) (endoTileY D q A k) (endoTileWidth A k) 1 f‖^2 =
      ∫ z in tileOpen D q A k,(f z)^2 := by
  change (endoTileScale D q k)^2 * ‖endoAffinePullbackLinear (endo_tile_scale_pos D q k) _ _ _ _ f‖^2=_
  rw [endo_affine_pullback_norm_sq]
  have HR : (endoTileScale D q k)^2 * (endoTileScale D q k)⁻¹^2=1 := by
    rw [←mul_pow,mul_inv_cancel₀ (endo_tile_scale_pos D q k).ne',one_pow]
  rw [←mul_assoc,HR,one_mul,mul_one,←endo_tile_closed_rect,endo_tile_closed_measure_eq]

#print axioms endo_tile_measure_sum
#print axioms endo_tile_closed_measure_eq
#print axioms endo_tile_pullback_mass_identity
end EndoConnected
