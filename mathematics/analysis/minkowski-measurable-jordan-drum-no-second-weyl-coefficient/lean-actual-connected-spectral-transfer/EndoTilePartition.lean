import EndoDirichletGraph
import EndoPhysicalSprayTube
import EndoPassageContainment

open Set MeasureTheory EndoSpray EndoJordan
open scoped ENNReal
noncomputable section
namespace EndoConnected

def altCut (L R : ℕ→ℝ) (i : ℕ) : ℝ := if i%2=0 then L (i/2) else R (i/2)

theorem alt_even (L R : ℕ→ℝ) (i : ℕ) : altCut L R (2*i)=L i := by
  unfold altCut
  rw [show (2*i)%2=0 by omega,if_pos rfl,show 2*i/2=i by omega]

theorem alt_odd (L R : ℕ→ℝ) (i : ℕ) : altCut L R (2*i+1)=R i := by
  unfold altCut
  rw [show (2*i+1)%2=1 by omega,if_neg (by decide),show (2*i+1)/2=i by omega]

theorem alt_mono (L R : ℕ→ℝ) (hl : ∀ i,L i≤R i) (hr : ∀ i,R i≤L (i+1)) :
    Monotone (altCut L R) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases h : n%2=0
  · have hn : n=2*(n/2) := by omega
    nth_rewrite 1 [hn]
    rw [show n+1=2*(n/2)+1 by omega,alt_even,alt_odd]
    exact hl _
  · have hn : n=2*(n/2)+1 := by omega
    nth_rewrite 1 [hn]
    rw [show n+1=2*(n/2+1) by omega,alt_odd,alt_even]
    exact hr _

def band (C : ℕ→ℝ) (i : ℕ) : Set ℝ := Ioo (C i) (C (i+1))

theorem band_address {C : ℕ→ℝ} (hC : Monotone C) {x : ℝ} {a b : ℕ}
    (ha : x∈band C a) (hb : x∈band C b) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim (not_lt_of_ge (hC (by omega : a+1≤b)) (hb.1.trans ha.2))
  · exact h
  · exact False.elim (not_lt_of_ge (hC (by omega : b+1≤a)) (ha.1.trans hb.2))

def majorCut (D : ℝ) (q : ℕ) : ℕ→ℝ :=
  altCut (originX D q) (fun n=>originX D q n+boxX D q n)

def minorX (D : ℝ) (q n : ℕ) (A : Bool) : ℕ→ℝ :=
  altCut (colX D q n A) (fun i=>colX D q n A i+EndoJordan.roomWidth D q n A i)
def minorY (D : ℝ) (q n : ℕ) : ℕ→ℝ :=
  altCut (rowY D q n) (fun i=>rowY D q n i+radius D q n)

theorem major_mono (D : ℝ) (q : ℕ) : Monotone (majorCut D q) := by
  apply alt_mono
  · intro i; linarith [boxX_pos D q i]
  · intro i; rw [origin_succ]; have hh : 0 < interGap D q i := actual_passSide_pos D q ⟨i,.inr (.inr ())⟩; linarith

theorem minorX_mono (D : ℝ) (q n : ℕ) (A : Bool) : Monotone (minorX D q n A) := by
  apply alt_mono
  · intro i; linarith [roomWidth_pos D q n A i]
  · intro i; rw [colX_succ]; linarith [gap_pos D q n]

theorem roomY_next (D : ℝ) (q n i : ℕ) : rowY D q n (i+1)=rowY D q n i+radius D q n+gap D q n := by
  unfold rowY; push_cast; ring

theorem minorY_mono (D : ℝ) (q n : ℕ) : Monotone (minorY D q n) := by
  apply alt_mono
  · intro i; linarith [radius_pos D q n]
  · intro i; rw [roomY_next]; linarith [gap_pos D q n]

def tileOpen (D : ℝ) (q : ℕ) (A : ℕ→Bool) : TileId q→Set Plane :=
  Sum.elim (openRoomAt D q A) (openPassAt D q A)

def tileAddr {q : ℕ} (k : TileId q) : ℕ×ℕ×ℕ :=
  match k with
  | .inl ⟨n,(i,j)⟩ => (2*n,2*j.val,2*i.val)
  | .inr ⟨n,.inl (i,j)⟩ => (2*n,2*j.val+1,2*i.val)
  | .inr ⟨n,.inr (.inl i)⟩ => (2*n,0,2*i.val+1)
  | .inr ⟨n,.inr (.inr _)⟩ => (2*n+1,0,0)


theorem tileAddr_inj (q : ℕ) : Function.Injective (@tileAddr q) := by
  rintro (⟨n,⟨i,j⟩⟩|⟨n,r⟩) (⟨m,⟨i',j'⟩⟩|⟨m,s⟩) hh
  · simp only [tileAddr,Prod.mk.injEq] at hh
    have h : n=m := by omega
    subst m
    have hi : i=i' := Fin.ext (by omega)
    have hj : j=j' := Fin.ext (by omega)
    subst i'; subst j'; rfl
  · rcases s with (⟨i',j'⟩|i'|u) <;> simp only [tileAddr,Prod.mk.injEq] at hh <;> omega
  · rcases r with (⟨i,j⟩|i|u) <;> simp only [tileAddr,Prod.mk.injEq] at hh <;> omega
  · rcases r with (⟨i,j⟩|i|u) <;> rcases s with (⟨i',j'⟩|i'|u') <;>
      simp only [tileAddr,Prod.mk.injEq] at hh <;> try omega
    · have h : n=m := by omega
      subst m
      have hi : i=i' := Fin.ext (by omega)
      have hj : j=j' := Fin.ext (by omega)
      subst i'; subst j'; rfl
    · have h : n=m := by omega
      subst m
      have hi : i=i' := Fin.ext (by omega)
      subst i'; rfl
    · have h : n=m := by omega
      subst m
      cases u; cases u'; rfl

theorem tile_major_mem (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) {z : Plane}
    (h : z∈tileOpen D q A k) : z.1∈band (majorCut D q) (tileAddr k).1 := by
  rcases k with (⟨n,⟨i,j⟩⟩|⟨n,r⟩)
  · change z∈openRoomAt D q A ⟨n,⟨i,j⟩⟩ at h
    rw [openRoomAt_eq_openRect] at h
    change z.1∈band (majorCut D q) (2*n)
    unfold band majorCut
    rw [alt_even,alt_odd]
    exact ⟨(origin_le_colX D q n (A n) j.val).trans_lt h.1.1,
      h.1.2.trans_le (roomRight_le_edge D q n (A n) j.val j.isLt)⟩
  · rcases r with (⟨i,j⟩|i|u)
    · change z∈openPassAt D q A ⟨n,.inl (i,j)⟩ at h
      have hh : z∈horizontalPassage D q n (A n) i.val j.val :=
        ⟨⟨h.1.1.le,h.1.2.le⟩, ⟨h.2.1.le,h.2.2.le⟩⟩
      change z.1∈band (majorCut D q) (2*n)
      unfold band majorCut
      rw [alt_even,alt_odd]
      exact horizontal_strict_block_x D q n (A n) i j hh
    · change z∈openPassAt D q A ⟨n,.inr (.inl i)⟩ at h
      have hh : z∈verticalPassage D q n (A n) i.val :=
        ⟨⟨h.1.1.le,h.1.2.le⟩, ⟨h.2.1.le,h.2.2.le⟩⟩
      change z.1∈band (majorCut D q) (2*n)
      unfold band majorCut
      rw [alt_even,alt_odd]
      exact vertical_strict_block_x D q n (A n) i hh
    · change z∈openPassAt D q A ⟨n,.inr (.inr u)⟩ at h
      change z.1∈band (majorCut D q) (2*n+1)
      unfold band majorCut
      rw [alt_odd,show 2*n+1+1=2*(n+1) by omega,alt_even,origin_succ]
      exact h.1

theorem tile_minor_mem (D : ℝ) (q : ℕ) (A : ℕ→Bool) (k : TileId q) {z : Plane}
    (h : z∈tileOpen D q A k) (he : (tileAddr k).1%2=0) :
    let n := (tileAddr k).1/2
    z.1∈band (minorX D q n (A n)) (tileAddr k).2.1 ∧
      z.2∈band (minorY D q n) (tileAddr k).2.2 := by
  rcases k with (⟨n,⟨i,j⟩⟩|⟨n,r⟩)
  · change z∈openRoomAt D q A ⟨n,⟨i,j⟩⟩ at h
    rw [openRoomAt_eq_openRect] at h
    simp only [tileAddr,show 2*n/2=n by omega]
    unfold band minorX minorY
    rw [alt_even,alt_odd,alt_even,alt_odd]
    exact h
  · rcases r with (⟨i,j⟩|i|u)
    · change z∈openPassAt D q A ⟨n,.inl (i,j)⟩ at h
      simp only [tileAddr,show 2*n/2=n by omega]
      unfold band minorX minorY
      rw [alt_odd,show 2*j.val+1+1=2*(j.val+1) by omega,alt_even,
        alt_even,alt_odd,colX_succ]
      refine ⟨h.1,?_⟩
      have hG := gap_lt_radius D q n
      change rowY D q n i.val<z.2 ∧ z.2<rowY D q n i.val+radius D q n
      have hl := h.2.1
      have hr := h.2.2
      change rowY D q n i.val+(radius D q n-gap D q n)/2<z.2 at hl
      change z.2<rowY D q n i.val+(radius D q n-gap D q n)/2+gap D q n at hr
      exact ⟨by linarith,by linarith⟩
    · change z∈openPassAt D q A ⟨n,.inr (.inl i)⟩ at h
      simp only [tileAddr,show 2*n/2=n by omega]
      unfold band minorX minorY
      rw [show (0:ℕ)=2*0 by rfl,alt_even,show 2*0+1=2*0+1 by rfl,alt_odd,
        alt_odd,show 2*i.val+1+1=2*(i.val+1) by omega,alt_even,roomY_next,
        show colX D q n (A n) 0=originX D q n by simp [colX]]
      refine ⟨?_,h.2⟩
      have hG := roomWidth_gt_gap D q n (A n) 0
      have hl := h.1.1
      have hr := h.1.2
      change originX D q n+(EndoJordan.roomWidth D q n (A n) 0-gap D q n)/2<z.1 at hl
      change z.1<originX D q n+(EndoJordan.roomWidth D q n (A n) 0-gap D q n)/2+gap D q n at hr
      exact ⟨by linarith,by linarith⟩
    · change (2*n+1)%2=0 at he
      omega

theorem tileOpen_pairwise (D : ℝ) (q : ℕ) (A : ℕ→Bool) :
    Pairwise (fun i j => Disjoint (tileOpen D q A i) (tileOpen D q A j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro z hi hj
  apply hij
  apply tileAddr_inj
  have hm := band_address (major_mono D q) (tile_major_mem D q A i hi) (tile_major_mem D q A j hj)
  by_cases h : (tileAddr i).1%2=0
  · have hj' := tile_minor_mem D q A j hj (hm ▸ h)
    rw [←hm] at hj'
    have hi' := tile_minor_mem D q A i hi h
    have hx := band_address (minorX_mono D q ((tileAddr i).1/2) _) hi'.1 hj'.1
    have hy := band_address (minorY_mono D q ((tileAddr i).1/2)) hi'.2 hj'.2
    exact Prod.ext hm (Prod.ext hx hy)
  · have hz (k : TileId q) (hn : (tileAddr k).1%2≠0) : (tileAddr k).2=(0,0) := by
      rcases k with (⟨n,⟨i,j⟩⟩|⟨n,r⟩)
      · simp [tileAddr] at hn
      · rcases r with (⟨i,j⟩|i|u) <;> simp [tileAddr] at hn ⊢
    exact Prod.ext hm ((hz i h).trans (hz j (hm ▸ h)).symm)

#print axioms tileOpen_pairwise
end EndoConnected
