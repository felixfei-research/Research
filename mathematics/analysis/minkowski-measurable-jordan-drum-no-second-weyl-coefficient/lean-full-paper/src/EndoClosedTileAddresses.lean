import EndoTileVolume
import EndoPhysicalTilePullback
open Set Filter MeasureTheory EndoJordan
open scoped Topology BigOperators ENNReal
noncomputable section
namespace EndoConnected
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
def endoClosedBand (C : ℕ→ℝ) (i : ℕ) : Set ℝ := Icc (C i) (C (i+1))

theorem endo_band_address {C : ℕ→ℝ} (hC : Monotone C) {x : ℝ} {a b : ℕ}
    (ha : x∈band C a) (hb : x∈endoClosedBand C b) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (not_lt_of_ge (hC (by omega : a+1≤b)) (lt_of_le_of_lt hb.1 ha.2))
  · exact h
  · exact False.elim (not_lt_of_ge (hC (by omega : b+1≤a)) (ha.1.trans_le hb.2))

theorem endo_tile_major_closed (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) {z : Plane}
    (h : z∈tileClosed D q A k) : z.1∈endoClosedBand (majorCut D q) (tileAddr k).1 := by
  rcases k with (⟨n,⟨i,j⟩⟩|⟨n,r⟩)
  · change z∈closedRoomAt D q A ⟨n,⟨i,j⟩⟩ at h
    change z.1∈endoClosedBand (majorCut D q) (2*n)
    unfold endoClosedBand majorCut
    rw [alt_even,alt_odd]
    exact ⟨(origin_le_colX D q n (A n) j.val).trans h.1.1,
      h.1.2.trans (roomRight_le_edge D q n (A n) j.val j.isLt)⟩
  · rcases r with (⟨i,j⟩|i|u)
    · change z∈closedPassAt D q A ⟨n,.inl (i,j)⟩ at h
      have hh : z∈horizontalPassage D q n (A n) i.val j.val :=
        h
      change z.1∈endoClosedBand (majorCut D q) (2*n)
      unfold endoClosedBand majorCut
      rw [alt_even,alt_odd]
      exact ⟨(horizontal_strict_block_x D q n (A n) i j hh).1.le,(horizontal_strict_block_x D q n (A n) i j hh).2.le⟩
    · change z∈closedPassAt D q A ⟨n,.inr (.inl i)⟩ at h
      have hh : z∈verticalPassage D q n (A n) i.val :=
        h
      change z.1∈endoClosedBand (majorCut D q) (2*n)
      unfold endoClosedBand majorCut
      rw [alt_even,alt_odd]
      exact ⟨(vertical_strict_block_x D q n (A n) i hh).1.le,(vertical_strict_block_x D q n (A n) i hh).2.le⟩
    · change z∈closedPassAt D q A ⟨n,.inr (.inr u)⟩ at h
      change z.1∈endoClosedBand (majorCut D q) (2*n+1)
      unfold endoClosedBand majorCut
      rw [alt_odd,show 2*n+1+1=2*(n+1) by omega,alt_even,origin_succ]
      exact h.1

theorem endo_tile_minor_closed (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) {z : Plane}
    (h : z∈tileClosed D q A k) (he : (tileAddr k).1%2=0) :
    let n := (tileAddr k).1/2
    z.1∈endoClosedBand (minorX D q n (A n)) (tileAddr k).2.1 ∧
      z.2∈endoClosedBand (minorY D q n) (tileAddr k).2.2 := by
  rcases k with (⟨n,⟨i,j⟩⟩|⟨n,r⟩)
  · change z∈closedRoomAt D q A ⟨n,⟨i,j⟩⟩ at h
    simp only [tileAddr,show 2*n/2=n by omega]
    unfold endoClosedBand minorX minorY
    rw [alt_even,alt_odd,alt_even,alt_odd]
    exact h
  · rcases r with (⟨i,j⟩|i|u)
    · change z∈closedPassAt D q A ⟨n,.inl (i,j)⟩ at h
      simp only [tileAddr,show 2*n/2=n by omega]
      unfold endoClosedBand minorX minorY
      rw [alt_odd,show 2*j.val+1+1=2*(j.val+1) by omega,alt_even,
        alt_even,alt_odd,colX_succ]
      refine ⟨h.1,?_⟩
      have hG := gap_lt_radius D q n
      change rowY D q n i.val≤z.2 ∧ z.2≤rowY D q n i.val+radius D q n
      have hl := h.2.1
      have hr := h.2.2
      change rowY D q n i.val+(radius D q n-gap D q n)/2≤z.2 at hl
      change z.2≤rowY D q n i.val+(radius D q n-gap D q n)/2+gap D q n at hr
      exact ⟨by linarith,by linarith⟩
    · change z∈closedPassAt D q A ⟨n,.inr (.inl i)⟩ at h
      simp only [tileAddr,show 2*n/2=n by omega]
      unfold endoClosedBand minorX minorY
      rw [show (0:ℕ)=2*0 by rfl,alt_even,show 2*0+1=2*0+1 by rfl,alt_odd,
        alt_odd,show 2*i.val+1+1=2*(i.val+1) by omega,alt_even,roomY_next,
        show colX D q n (A n) 0=originX D q n by simp [colX]]
      refine ⟨?_,h.2⟩
      have hG := roomWidth_gt_gap D q n (A n) 0
      have hl := h.1.1
      have hr := h.1.2
      change originX D q n+(EndoJordan.roomWidth D q n (A n) 0-gap D q n)/2≤z.1 at hl
      change z.1≤originX D q n+(EndoJordan.roomWidth D q n (A n) 0-gap D q n)/2+gap D q n at hr
      exact ⟨by linarith,by linarith⟩
    · change (2*n+1)%2=0 at he
      omega

#print axioms endo_band_address
#print axioms endo_tile_major_closed
#print axioms endo_tile_minor_closed
end EndoConnected