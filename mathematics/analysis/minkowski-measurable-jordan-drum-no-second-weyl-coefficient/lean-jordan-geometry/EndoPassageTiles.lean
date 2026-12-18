import EndoOpenTileUpper
import EndoGapSum
noncomputable section
namespace EndoJordan
open Set MeasureTheory
open scoped ENNReal

abbrev PassageAtBlock (q n : ℕ) :=
  (Fin (rows q n) × Fin (2*rows q n-1)) ⊕ (Fin (rows q n-1) ⊕ Unit)
abbrev PassageId (q : ℕ) := Σ n, PassageAtBlock q n
abbrev TileId (q : ℕ) := RoomId q ⊕ PassageId q

def passX (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : PassageId q) : ℝ :=
  match k.2 with
  | .inl (i,j) => colX D q k.1 (A k.1) j.val+roomWidth D q k.1 (A k.1) j.val
  | .inr (.inl i) => originX D q k.1+(roomWidth D q k.1 (A k.1) 0-gap D q k.1)/2
  | .inr (.inr _) => originX D q k.1+boxX D q k.1

def passY (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : PassageId q) : ℝ :=
  match k.2 with
  | .inl (i,j) => rowY D q k.1 i.val+(radius D q k.1-gap D q k.1)/2
  | .inr (.inl i) => rowY D q k.1 i.val+radius D q k.1
  | .inr (.inr _) => (min (radius D q k.1) (radius D q (k.1+1))-interGap D q k.1)/2

def passSide (D : ℝ) (q : ℕ) (k : PassageId q) : ℝ :=
  match k.2 with
  | .inl _ | .inr (.inl _) => gap D q k.1
  | .inr (.inr _) => interGap D q k.1

def closedPassAt (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : PassageId q) : Set Plane :=
  rect (passX D q A k) (passY D q A k) (passSide D q k) (passSide D q k)

def openPassAt (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : PassageId q) : Set Plane :=
  openRect (passX D q A k) (passY D q A k) (passSide D q k) (passSide D q k)

theorem passSide_nonneg (D : ℝ) (q : ℕ) (k : PassageId q) : 0≤passSide D q k := by
  rcases k with ⟨n,(h|v|u)⟩
  · exact (gap_pos D q n).le
  · exact (gap_pos D q n).le
  · exact (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le

theorem passSide_le_budget (D : ℝ) (q : ℕ) (k : PassageId q) :
    passSide D q k≤tileGapBudget D q k.1 := by
  have hI (n : ℕ) : 0 ≤ interGap D q n :=
    (mul_pos (radius_pos _ _ _) (Real.exp_pos _)).le
  rcases k with ⟨n,(h|v|u)⟩
  · change gap D q n ≤ gap D q n+interGap D q n+interGap D q (n-1)
    linarith [hI n,hI (n-1)]
  · change gap D q n ≤ gap D q n+interGap D q n+interGap D q (n-1)
    linarith [hI n,hI (n-1)]
  · change interGap D q n ≤ gap D q n+interGap D q n+interGap D q (n-1)
    linarith [hI (n-1),gap_pos D q n]

theorem passage_count_le (q n : ℕ) :
    Fintype.card (PassageAtBlock q n) ≤ 4*(rows q n)^2 := by
  simp only [PassageAtBlock,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit]
  have H : 0<rows q n := by unfold rows; positivity
  generalize rows q n = r at *
  have hs : r*(2*r-1)≤r*(2*r) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hr : r≤r*r := by simpa using Nat.mul_le_mul_right r (show 1≤r by omega)
  have he : r*(2*r)=2*(r*r) := by ring
  rw [he] at hs
  rw [pow_two]
  omega

theorem closedPassAt_sub_closed (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : PassageId q) :
    closedPassAt D q A k ⊆ assembledClosed D q A := by
  intro z hz
  rcases k with ⟨n,(⟨i,j⟩|i|u)⟩
  · exact Or.inr (mem_iUnion.mpr ⟨n,Or.inl (Or.inl (Or.inr (mem_iUnion.mpr
      ⟨i,mem_iUnion.mpr ⟨j,hz⟩⟩)))⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨n,Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hz⟩))⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨n,Or.inr hz⟩)

theorem actual_all_closed_tiles (D : ℝ) (q : ℕ) (A : ℕ→Bool) :
    assembledClosed D q A = {terminalPoint D q} ∪
      ((⋃ k, closedRoomAt D q A k) ∪ ⋃ k, closedPassAt D q A k) := by
  ext z
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · right
      obtain ⟨n,((hR|hH)|hV)|hI⟩ := mem_iUnion.mp h
      · left
        obtain ⟨i,h⟩ := mem_iUnion.mp hR
        obtain ⟨j,h⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨n,i,j⟩,h⟩
      · right
        obtain ⟨i,h⟩ := mem_iUnion.mp hH
        obtain ⟨j,h⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨n,.inl (i,j)⟩,h⟩
      · right
        obtain ⟨i,h⟩ := mem_iUnion.mp hV
        exact mem_iUnion.mpr ⟨⟨n,.inr (.inl i)⟩,h⟩
      · exact Or.inr (mem_iUnion.mpr ⟨⟨n,.inr (.inr ())⟩,hI⟩)
  · rintro (h|h|h)
    · exact Or.inl h
    · obtain ⟨⟨n,i,j⟩,h⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨n,Or.inl (Or.inl (Or.inl
        (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,h⟩⟩)))⟩)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact closedPassAt_sub_closed D q A i hi

#print axioms actual_all_closed_tiles
end EndoJordan
