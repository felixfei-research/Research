import EndoClosedTileAddresses
import EndoTileData
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Classical

abbrev BlockTile (q n : ℕ) := (Fin (rows q n) × Fin (2*rows q n)) ⊕ PassageAtBlock q n

def endoBlockTileId {q n : ℕ} : BlockTile q n → TileId q
  | .inl i=>.inl ⟨n,i⟩
  | .inr i=>.inr ⟨n,i⟩

theorem endo_assembled_block_tiles (D : ℝ) (q n : ℕ) (A : ℕ→Bool) :
    assembledBlock D q n (A n) = ⋃ i : BlockTile q n, tileClosed D q A (endoBlockTileId i) := by
  ext z
  constructor
  · rintro (((hR|hH)|hV)|hI)
    · obtain ⟨i,hI⟩:=mem_iUnion.mp hR
      obtain ⟨j,hJ⟩:=mem_iUnion.mp hI
      exact mem_iUnion.mpr ⟨.inl (i,j),hJ⟩
    · obtain ⟨i,hI⟩:=mem_iUnion.mp hH
      obtain ⟨j,hJ⟩:=mem_iUnion.mp hI
      exact mem_iUnion.mpr ⟨.inr (.inl (i,j)),hJ⟩
    · obtain ⟨i,hI⟩:=mem_iUnion.mp hV
      exact mem_iUnion.mpr ⟨.inr (.inr (.inl i)),hI⟩
    · exact mem_iUnion.mpr ⟨.inr (.inr (.inr ())),hI⟩
  · rintro h
    obtain ⟨i,hi⟩:=mem_iUnion.mp h
    rcases i with ⟨i,j⟩|⟨i,j⟩|i|u
    · exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hi⟩⟩)))
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hi⟩⟩)))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hi⟩))
    · exact Or.inr hi

def endoBlockExceptTile (D : ℝ) (q n : ℕ) (A : ℕ→Bool) (k : TileId q) : Set Plane :=
  ⋃ i : BlockTile q n, if endoBlockTileId i=k then ∅ else tileClosed D q A (endoBlockTileId i)
def endoBodyExceptTile (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) : Set Plane :=
  {terminalPoint D q} ∪ ⋃ n,endoBlockExceptTile D q n A k

theorem endo_blockExceptTile_sub (D : ℝ) (q n : ℕ) (A : ℕ→Bool) (k : TileId q) :
    endoBlockExceptTile D q n A k⊆assembledBlock D q n (A n) := by
  intro z hz
  rw [endo_assembled_block_tiles]
  obtain ⟨i,hi⟩:=mem_iUnion.mp hz
  by_cases h:endoBlockTileId i=k
  · simp [h] at hi
  · exact mem_iUnion.mpr ⟨i,by simpa [h] using hi⟩

theorem endo_blockExceptTile_closed (D : ℝ) (q n : ℕ) (A : ℕ→Bool) (k : TileId q) :
    IsClosed (endoBlockExceptTile D q n A k) := by
  apply isClosed_iUnion_of_finite
  intro i
  split_ifs
  · exact isClosed_empty
  · rw [endo_tile_closed_rect]
    exact isClosed_rect _ _ _ _

theorem endo_bodyExceptTile_closed {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (k : TileId q) :
    IsClosed (endoBodyExceptTile D q A k) := by
  apply closed_union_with_tail _ _ (fun n=>endo_blockExceptTile_closed D q n A k)
  intro ε he
  exact (assembled_tails_in_ball hd hD q hq A ε he).mono
    (fun n hn => (endo_blockExceptTile_sub D q n A k).trans hn)

theorem endo_allTiles_except (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) :
    assembledClosed D q A=tileClosed D q A k ∪ endoBodyExceptTile D q A k := by
  ext z
  constructor
  · rintro (hp|hu)
    · exact Or.inr (Or.inl hp)
    · obtain ⟨n,hn⟩:=mem_iUnion.mp hu
      rw [endo_assembled_block_tiles] at hn
      obtain ⟨i,hi⟩:=mem_iUnion.mp hn
      by_cases he : endoBlockTileId i=k
      · exact Or.inl (he ▸ hi)
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i,by simpa [he] using hi⟩⟩))
  · rintro (h|hp|hu)
    · rw [actual_all_closed_tiles]
      rcases k with k|k
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨k,h⟩))
      · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨k,h⟩))
    · exact Or.inl hp
    · obtain ⟨n,hn⟩:=mem_iUnion.mp hu
      exact Or.inr (mem_iUnion.mpr ⟨n,endo_blockExceptTile_sub D q n A k hn⟩)

theorem endo_unique_tile_exterior {D : ℝ} (hd : 1<D) (hD : D<2) (q : ℕ)
    (hq : (D-1)/(2-D)<(q:ℝ)) (A : ℕ→Bool) (k : TileId q) {z : Plane}
    (htip : z≠terminalPoint D q) (hi : z∉tileOpen D q A k)
    (hu : ∀ l : TileId q,z∈tileClosed D q A l→l=k) :
    z∉assembledDomain D q A := by
  have H : z∉endoBodyExceptTile D q A k := by
    rintro (h|h)
    · exact htip h
    · obtain ⟨n,hn⟩:=mem_iUnion.mp h
      obtain ⟨i,hi'⟩:=mem_iUnion.mp hn
      by_cases he : endoBlockTileId i=k
      · simp [he] at hi'
      · exact he (hu _ (by simpa [he] using hi'))
  intro hh
  apply hi
  rw [tile_open_eq_interior]
  apply interior_union_outside_other (endo_bodyExceptTile_closed hd hD q hq A k) H
  rw [←endo_allTiles_except]
  exact hh

theorem endo_strict_address_unique (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) {z : Plane}
    (hm : z.1∈band (majorCut D q) (tileAddr k).1)
    (hmn : (tileAddr k).1%2=0 →
      z.1∈band (minorX D q ((tileAddr k).1/2) (A ((tileAddr k).1/2))) (tileAddr k).2.1 ∧
      z.2∈band (minorY D q ((tileAddr k).1/2)) (tileAddr k).2.2) :
    ∀ l : TileId q,z∈tileClosed D q A l→l=k := by
  intro l hl
  apply tileAddr_inj
  have h := endo_band_address (major_mono D q) hm (endo_tile_major_closed D q A l hl)
  by_cases he:(tileAddr k).1%2=0
  · have HH := endo_tile_minor_closed D q A l hl (h ▸ he)
    rw [←h] at HH
    obtain ⟨hx,hy⟩:=hmn he
    have hx' := endo_band_address (minorX_mono D q _ _) hx HH.1
    have hy' := endo_band_address (minorY_mono D q _) hy HH.2
    exact Prod.ext h.symm (Prod.ext hx'.symm hy'.symm)
  · have hz (k : TileId q) (hn : (tileAddr k).1%2≠0) : (tileAddr k).2=(0,0) := by
      rcases k with (⟨n,⟨i,j⟩⟩|⟨n,r⟩)
      · simp [tileAddr] at hn
      · rcases r with (⟨i,j⟩|i|u) <;> simp [tileAddr] at hn ⊢
    exact Prod.ext h.symm ((hz l (h ▸ he)).trans (hz k he).symm)

#print axioms endo_unique_tile_exterior
#print axioms endo_strict_address_unique
end EndoConnected
