import EndoTilePartition
import EndoBlockEmptyArea

open Set Filter MeasureTheory EndoSpray EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected

def tileClosed (D : ℝ) (q : ℕ) (A : ℕ→Bool) : TileId q→Set Plane :=
  Sum.elim (closedRoomAt D q A) (closedPassAt D q A)

theorem tile_open_eq_interior (D : ℝ) (q : ℕ) (A : ℕ→Bool) (i : TileId q) :
    tileOpen D q A i=interior (tileClosed D q A i) := by
  rcases i with i|i
  · rfl
  · exact (closed_rect_inner_eq _ _ _ _).symm

theorem tile_boundary_null (D : ℝ) (q : ℕ) (A : ℕ→Bool) (i : TileId q) :
    volume (tileClosed D q A i \ tileOpen D q A i)=0 := by
  rw [tile_open_eq_interior]
  rcases i with i|i
  · exact closed_rect_boundary_null _ _ _ _
  · exact closed_rect_boundary_null _ _ _ _

theorem tileOpen_in_domain (D : ℝ) (q : ℕ) (A : ℕ→Bool) (i : TileId q) :
    tileOpen D q A i⊆assembledDomain D q A := by
  rcases i with i|i
  · exact openRoomAt_subdomain i
  · change openPassAt D q A i⊆_
    unfold openPassAt
    rw [←closed_rect_inner_eq]
    exact interior_mono (closedPassAt_sub_closed D q A i)

theorem open_tile_union_volume (D : ℝ) (q : ℕ) (A : ℕ→Bool) :
    volume (assembledDomain D q A) = ∑' i : TileId q, volume (tileOpen D q A i) := by
  let T := ⋃ i : TileId q, tileOpen D q A i
  let B := {terminalPoint D q} ∪ ⋃ i : TileId q, tileClosed D q A i \ tileOpen D q A i
  have hB : volume B=0 := measure_union_null (measure_singleton _)
    (measure_iUnion_null fun i => tile_boundary_null D q A i)
  have hu : assembledDomain D q A⊆T∪B := by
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
  have hLower : T⊆assembledDomain D q A := iUnion_subset (tileOpen_in_domain D q A)
  have hT : volume (assembledDomain D q A)=volume T :=
    le_antisymm ((measure_mono hu).trans ((measure_union_le _ _).trans_eq (by rw [hB,add_zero])))
      (measure_mono hLower)
  rw [hT,measure_iUnion (tileOpen_pairwise D q A)]
  intro i
  rw [tile_open_eq_interior]
  exact isOpen_interior.measurableSet

theorem room_volume_sum (D : ℝ) (q : ℕ) (A : ℕ→Bool) (hd : 1<D) (hD : D<2) :
    (∑' i : RoomId q, volume (openRoomAt D q A i))=ENNReal.ofReal (paperArea D (2*q)) := by
  rw [ENNReal.tsum_sigma']
  have hBlock (n : ℕ) :
      (∑' i : Fin (rows q n)×Fin (2*rows q n), volume (openRoomAt D q A ⟨n,i⟩)) =
        ENNReal.ofReal ((5/2:ℝ)*(rows q n:ℝ)^2*radius D q n^2) := by
    rw [←bareRooms_measure D q n (A n)]
    unfold bareRooms
    simp_rw [openRoomAt_eq_openRect]
    apply (measure_iUnion ?_ ?_).symm
    · intro i j h
      have hh := tileOpen_pairwise D q A (show (Sum.inl ⟨n,i⟩ : TileId q)≠Sum.inl ⟨n,j⟩ from
        fun he=> h (by cases he; rfl))
      change Disjoint (openRoomAt D q A ⟨n,i⟩) (openRoomAt D q A ⟨n,j⟩) at hh
      simpa only [openRoomAt_eq_openRect] using hh
    · intro i
      exact (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  simp_rw [hBlock]
  unfold paperArea
  rw [←tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg
    (fun n=>mul_nonneg (by norm_num) (sq_nonneg _)) ((summable_paperScale_sq hd hD (2*q)).mul_left _)]
  let f := fun n : ℕ => ENNReal.ofReal ((5/2:ℝ)*paperScale D (2*q) n^2)
  change (∑' n, ENNReal.ofReal ((5/2:ℝ)*(rows q n:ℝ)^2*radius D q n^2))=(∑' n,f n)
  rw [← (pairIndex q).tsum_eq f,ENNReal.tsum_sigma']
  apply tsum_congr
  intro n
  rw [tsum_fintype]
  simp only [f,paperScale_pairIndex,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,blockPairCount,Nat.cast_pow]
  rw [←ENNReal.ofReal_natCast (rows q n),←ENNReal.ofReal_pow (Nat.cast_nonneg _) (2:ℕ),
    ←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

theorem passage_volume_sum (D : ℝ) (q : ℕ) (A : ℕ→Bool) (hD : 0<D) :
    (∑' i : PassageId q, volume (openPassAt D q A i))=ENNReal.ofReal (passageTotalArea D q) := by
  have hs := actual_passSides_summable hD q
  have H (i : PassageId q) : volume (openPassAt D q A i)=ENNReal.ofReal ((passSide D q i)^2) := by
    simp only [openPassAt,openRect,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,
      add_sub_cancel_left,←ENNReal.ofReal_mul (passSide_nonneg D q i),pow_two]
  simp_rw [H]
  apply (ENNReal.ofReal_tsum_of_nonneg (fun i=>sq_nonneg (passSide D q i)) ?_).symm
  refine (hs.mul_left (∑' i, passSide D q i)).of_nonneg_of_le (fun _=>sq_nonneg _) ?_
  intro k
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (hs.le_tsum k (fun j _=>passSide_nonneg D q j)) (passSide_nonneg D q k)

theorem actual_connected_area (D : ℝ) (q : ℕ) (A : ℕ→Bool) (hd : 1<D) (hD : D<2) :
    (volume (assembledDomain D q A)).toReal=paperArea D (2*q)+passageTotalArea D q := by
  rw [open_tile_union_volume,Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change ((∑' i : RoomId q, volume (openRoomAt D q A i)) +
    ∑' i : PassageId q, volume (openPassAt D q A i)).toReal = _
  rw [room_volume_sum D q A hd hD,passage_volume_sum D q A (by linarith)]
  have h1 : 0≤paperArea D (2*q) := mul_nonneg (by norm_num) (tsum_nonneg fun _ => sq_nonneg _)
  have h2 : 0≤passageTotalArea D q := tsum_nonneg fun _=>sq_nonneg _
  rw [←ENNReal.ofReal_add h1 h2,ENNReal.toReal_ofReal (add_nonneg h1 h2)]

#print axioms open_tile_union_volume
#print axioms actual_connected_area
end EndoConnected
