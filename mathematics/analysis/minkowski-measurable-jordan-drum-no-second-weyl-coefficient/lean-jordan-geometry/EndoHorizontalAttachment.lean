import EndoAttachmentBoundary
noncomputable section
namespace EndoJordan
open Set Filter
open scoped Topology

def leftTile (x l a b : ℝ) : Set Plane := Icc (x-l) x ×ˢ Icc a b
def rightTile (x r c d : ℝ) : Set Plane := Icc x (x+r) ×ˢ Icc c d
def door (x c d : ℝ) : Set Plane := {x} ×ˢ Ioo c d
def doorEnds (x c d : ℝ) : Set Plane := {(x,c),(x,d)}

theorem horizontal_contact (x l r a b c d : ℝ)
    (hl : 0<l) (hr : 0<r) (ha : a≤c) (hc : c<d) (hb : d≤b) :
    leftTile x l a b ∩ rightTile x r c d = door x c d ∪ doorEnds x c d := by
  ext p
  rcases p with ⟨u,v⟩
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,hL⟩,⟨⟨h₃,h₄⟩,hR⟩⟩
    have H : u=x := le_antisymm h₂ h₃
    subst u
    by_cases e₁ : v=c
    · subst v; exact Or.inr (by simp [doorEnds])
    · by_cases e₂ : v=d
      · subst v; exact Or.inr (by simp [doorEnds])
      · exact Or.inl ⟨rfl,lt_of_le_of_ne hR.1 (Ne.symm e₁),lt_of_le_of_ne hR.2 e₂⟩
  · intro H
    have hv : u=x ∧ c≤v ∧ v≤d := by
      rcases H with ⟨hu,hv₁,hv₂⟩|H
      · exact ⟨hu,hv₁.le,hv₂.le⟩
      · simp [doorEnds,Prod.mk.injEq] at H
        rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨rfl,by linarith,by linarith⟩
    obtain ⟨rfl,h₁,h₂⟩ := hv
    exact ⟨⟨⟨by linarith,le_rfl⟩,ha.trans h₁,h₂.trans hb⟩,
      ⟨⟨le_rfl,by linarith⟩,h₁,h₂⟩⟩

theorem horizontal_endpoints_external (x l r a b c d : ℝ) :
    doorEnds x c d ⊆ (interior (leftTile x l a b ∪ rightTile x r c d))ᶜ := by
  have hf : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (nhds 0) := by
    simp only [one_div]
    have H : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
      refine tendsto_atTop.2 fun b => ?_
      filter_upwards [(tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ))) b] with n hn
      linarith
    exact H.inv_tendsto_atTop
  have hp (n : ℕ) : 0 < 1/((n:ℝ)+1) := by positivity
  intro z hz
  simp [doorEnds] at hz
  rcases hz with rfl|rfl
  · exact missing_points_exclude_interior (p:=fun n => (x+1/((n:ℝ)+1),c-1/((n:ℝ)+1)))
      (by simpa only [add_zero,sub_zero] using
        (tendsto_const_nhds.add hf).prodMk_nhds (tendsto_const_nhds.sub hf))
      (by intro n H; rcases H with H|H
          · linarith [H.1.2,hp n]
          · linarith [H.2.1,hp n])
  · exact missing_points_exclude_interior (p:=fun n => (x+1/((n:ℝ)+1),d+1/((n:ℝ)+1)))
      (by simpa only [add_zero] using
        (tendsto_const_nhds.add hf).prodMk_nhds (tendsto_const_nhds.add hf))
      (by intro n H; rcases H with H|H
          · linarith [H.1.2,hp n]
          · linarith [H.2.2,hp n])

theorem horizontal_frontier_surgery (x l r a b c d : ℝ)
    (hl : 0<l) (hr : 0<r) (ha : a≤c) (hc : c<d) (hb : d≤b) :
    frontier (leftTile x l a b ∪ rightTile x r c d) =
      (frontier (leftTile x l a b) ∪ frontier (rightTile x r c d)) \ door x c d := by
  apply frontier_union_door (E:=doorEnds x c d) (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc) (horizontal_contact x l r a b c d hl hr ha hc hb) _
    (horizontal_endpoints_external x l r a b c d)
  exact (horizontal_open_join x l r c d hl hr).trans
    (interior_mono (union_subset_union (prod_mono Subset.rfl (Icc_subset_Icc ha hb)) Subset.rfl))

#print axioms horizontal_frontier_surgery
end EndoJordan
