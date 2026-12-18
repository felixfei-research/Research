import EndoLoopDoorCut
import EndoChainAttach
noncomputable section
namespace EndoJordan
open Set
open scoped Topology

def horizontalSpan (y a b : ℝ) : Set Plane := Icc a b ×ˢ {y}
def horizontalDoor (y a b : ℝ) : Set Plane := Ioo a b ×ˢ {y}
def horizontalEnds (y a b : ℝ) : Set Plane := {(a,y),(b,y)}

theorem horizontalSpan_diff (y a b : ℝ) :
    horizontalSpan y a b \ horizontalEnds y a b = horizontalDoor y a b := by
  ext z
  rcases z with ⟨c,d⟩
  simp only [horizontalSpan,horizontalDoor,horizontalEnds,mem_diff,mem_prod,mem_singleton_iff,mem_Icc,
    mem_Ioo,Prod.mk.injEq,mem_insert_iff]
  constructor
  · rintro ⟨⟨⟨hA,hB⟩,rfl⟩,H⟩
    exact ⟨⟨lt_of_le_of_ne hA (fun h => H (Or.inl ⟨h.symm,rfl⟩)),
      lt_of_le_of_ne hB (fun h => H (Or.inr ⟨h,rfl⟩))⟩,rfl⟩
  · rintro ⟨⟨hA,hB⟩,rfl⟩
    exact ⟨⟨⟨hA.le,hB.le⟩,rfl⟩,fun H => H.elim (fun h => hA.ne' h.1) (fun h => hB.ne h.1)⟩

theorem glue_vertical_jordan {K L : Set Plane} {y a b : ℝ}
    (hK : IsClosed K) (hL : IsClosed L) (hab : a<b)
    (hC : K∩L=horizontalSpan y a b)
    (hS : horizontalSpan y a b ⊆frontier K) (hT : horizontalSpan y a b ⊆frontier L)
    (hO : horizontalDoor y a b ⊆ interior (K∪L))
    (hE : horizontalEnds y a b ⊆ (interior (K∪L))ᶜ)
    {f g : ℝ→Plane} (hf : simpleLoop f) (hg : simpleLoop g)
    (hFr : f '' Icc 0 1=frontier K) (hGr : g '' Icc 0 1=frontier L)
    (hf0 : f 0∉horizontalSpan y a b) (hg0 : g 0∉horizontalSpan y a b) :
    ∃ F, simpleLoop F ∧ F '' Icc 0 1=frontier (K∪L) ∧ F 0=f 0 := by
  let S := horizontalSpan y a b
  let W := horizontalDoor y a b
  have hClosed : IsCompact S := isCompact_Icc.prod isCompact_singleton
  have hConnected : IsPreconnected S := isPreconnected_Icc.prod isPreconnected_singleton
  have hA : (a,y)∈S := ⟨⟨le_rfl,hab.le⟩,rfl⟩
  have hB : (b,y)∈S := ⟨⟨hab.le,le_rfl⟩,rfl⟩
  have hKi : InjOn Prod.fst S := by
    intro p hp q hq h
    have hp' : p.2=y := hp.2
    have hq' : q.2=y := hq.2
    exact Prod.ext h (hp'.trans hq'.symm)
  have hKr : Prod.fst '' S=Icc a b := by
    ext t
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.1
    · intro h
      exact ⟨(t,y),⟨h,rfl⟩,rfl⟩
  obtain ⟨G,hGc,hGi,hG0,hG1,hG⟩ := loop_exposed_door_arc hg (hGr.symm ▸ hT)
    hClosed hConnected hg0 hA hB continuous_fst hKi hKr hab rfl rfl
  have hEW : S=W∪horizontalEnds y a b := by
    change horizontalSpan y a b = horizontalDoor y a b ∪ _
    rw [← horizontalSpan_diff]
    exact (diff_union_of_subset (by
      rintro p (rfl|rfl)
      · exact hA
      · exact hB)).symm
  have hFr' := frontier_union_door hK hL (hC.trans hEW) hO hE
  rw [hGr] at hG
  change G '' Icc 0 1 = frontier L \ (horizontalSpan y a b \ horizontalEnds y a b) at hG
  rw [horizontalSpan_diff] at hG
  exact splice_at_door hK hL hf hFr hf0 hS hClosed hConnected hC (horizontalSpan_diff y a b).symm
    hA hB continuous_fst hKi hKr hab rfl rfl hGc hGi hG0 hG1 hG hFr'

theorem horizontal_door_open_join (y a b down up : ℝ) (hd : 0<down) (hu : 0<up) :
    horizontalDoor y a b ⊆ interior ((Icc a b ×ˢ Icc (y-down) y) ∪
      (Icc a b ×ˢ Icc y (y+up))) := by
  let U := Ioo a b ×ˢ Ioo (y-down) (y+up)
  apply subset_trans _ (interior_maximal (t:=U) _ (isOpen_Ioo.prod isOpen_Ioo))
  · rintro p ⟨hx,hy⟩
    have hy' : p.2=y := hy
    exact ⟨hx,by rw [hy']; constructor <;> linarith⟩
  · rintro p ⟨⟨a₀,b₀⟩,⟨c₀,d₀⟩⟩
    by_cases h : p.2≤y
    · exact Or.inl ⟨⟨a₀.le,b₀.le⟩,c₀.le,h⟩
    · exact Or.inr ⟨⟨a₀.le,b₀.le⟩,le_of_not_ge h,d₀.le⟩

theorem horizontal_frontier_of_bound {K : Set Plane} {y a b : ℝ}
    (hK : IsClosed K) (hS : horizontalSpan y a b⊆K)
    (hY : K⊆(univ:Set ℝ)×ˢ Iic y ∨ K⊆(univ:Set ℝ)×ˢ Ici y) :
    horizontalSpan y a b⊆frontier K := by
  intro p hp
  rw [hK.frontier_eq]
  refine ⟨hS hp,?_⟩
  intro H
  have H' : p.2=y := hp.2
  rcases hY with h|h
  · have hh := interior_mono h H
    simp only [interior_prod_eq,interior_univ,interior_Iic,mem_prod,mem_univ,true_and,mem_Iio] at hh
    linarith
  · have hh := interior_mono h H
    simp only [interior_prod_eq,interior_univ,interior_Ici,mem_prod,mem_univ,true_and,mem_Ioi] at hh
    linarith

#print axioms glue_vertical_jordan
end EndoJordan
