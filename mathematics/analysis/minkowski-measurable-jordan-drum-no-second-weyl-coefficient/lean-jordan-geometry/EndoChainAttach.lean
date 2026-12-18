import EndoAffineDoor
noncomputable section
namespace EndoJordan
open Set Filter
open scoped Topology

theorem open_door_external_vertical {K : Set Plane} {x c d : ℝ}
    (hK : IsClosed K) (hsub : K⊆Iic x ×ˢ (univ:Set ℝ)) (hface : doorSpan x c d ⊆ K) :
    doorSpan x c d⊆frontier K := by
  intro p hp
  rw [hK.frontier_eq]
  refine ⟨hface hp,?_⟩
  have H : p.1=x := hp.1
  intro H'
  have hh := interior_mono hsub H'
  simp only [interior_prod_eq,interior_Iic,interior_univ,mem_prod,mem_Iio,mem_univ,and_true] at hh
  linarith

theorem left_band_limit_points (x l a b : ℝ) (hl : 0<l)
    {E L : Set Plane} (hE : E⊆Iic (x-l)×ˢ (univ:Set ℝ))
    (hL : L⊆Ici x ×ˢ (univ:Set ℝ)) :
    doorEnds x a b⊆(interior (E∪leftTile x l a b ∪ L))ᶜ := by
  let δ : ℕ→ℝ := fun n => min (l/2) (1/((n:ℝ)+1))
  have hT : Tendsto δ atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
      refine tendsto_atTop.2 fun t => ?_
      filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ)) t] with n hn
      linarith
    simpa only [δ,one_div,min_eq_right (show 0≤l/2 by linarith)] using
      (tendsto_const_nhds (x:=l/2)).min H.inv_tendsto_atTop
  have hδ (n : ℕ) : 0<δ n ∧ δ n<l :=
    ⟨lt_min (by linarith) (by positivity), (min_le_left ..).trans_lt (by linarith)⟩
  intro z hz
  simp [doorEnds] at hz
  rcases hz with rfl|rfl
  · exact missing_points_exclude_interior (p:=fun n => (x-δ n,a-δ n))
      (by
        simpa only [sub_zero] using ((tendsto_const_nhds.sub hT).prodMk_nhds
          (tendsto_const_nhds.sub hT))) (fun n h => by
          rcases h with (h|h)|h
          · have H := (hE h).1
            change x-δ n≤x-l at H
            linarith [(hδ n).2]
          · have H := h.2.1
            change a≤a-δ n at H
            linarith [(hδ n).1]
          · have H := (hL h).1
            change x≤x-δ n at H
            linarith [(hδ n).1])
  · exact missing_points_exclude_interior (p:=fun n => (x-δ n,b+δ n))
      (by
        simpa only [sub_zero,add_zero] using ((tendsto_const_nhds.sub hT).prodMk_nhds
          (tendsto_const_nhds.add hT))) (fun n h => by
          rcases h with (h|h)|h
          · have H := (hE h).1
            change x-δ n≤x-l at H
            linarith [(hδ n).2]
          · have H := h.2.2
            change b+δ n≤b at H
            linarith [(hδ n).1]
          · have H := (hL h).1
            change x≤x-δ n at H
            linarith [(hδ n).1])

theorem right_band_limit_points (x r a b : ℝ)
    {K : Set Plane} (hK : K⊆Iic x ×ˢ (univ:Set ℝ)) :
    doorEnds x a b⊆(interior (K∪rightTile x r a b))ᶜ := by
  have hT : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := by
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
  · exact missing_points_exclude_interior (p:=fun n => (x+1/((n:ℝ)+1),a-1/((n:ℝ)+1)))
      (by simpa only [add_zero,sub_zero] using
        (tendsto_const_nhds.add hT).prodMk_nhds (tendsto_const_nhds.sub hT))
      (by intro n H; rcases H with H|H
          · have H' := (hK H).1
            change x+1/((n:ℝ)+1)≤x at H'
            linarith [hp n]
          · linarith [H.2.1,hp n])
  · exact missing_points_exclude_interior (p:=fun n => (x+1/((n:ℝ)+1),b+1/((n:ℝ)+1)))
      (by simpa only [add_zero] using
        (tendsto_const_nhds.add hT).prodMk_nhds (tendsto_const_nhds.add hT))
      (by intro n H; rcases H with H|H
          · have H' := (hK H).1
            change x+1/((n:ℝ)+1)≤x at H'
            linarith [hp n]
          · linarith [H.2.2,hp n])

theorem chain_attach_one {E : Set Plane} {x l r a b c d : ℝ}
    (hl : 0<l) (hr : 0<r) (hAB : a<b) (hCD : c<d)
    (hnest : a≤c ∧ d≤b ∨ c<a ∧ b<d)
    (hE : E⊆Iic (x-l)×ˢ (univ:Set ℝ))
    (hEK : IsClosed E)
    {f : ℝ→Plane} (hf : simpleLoop f) (hfR : f '' Icc 0 1=frontier (E∪leftTile x l a b))
    (hAnchor : (f 0).1<x) :
    ∃ F, simpleLoop F ∧ F '' Icc 0 1=frontier (E∪leftTile x l a b∪rightTile x r c d) ∧ F 0=f 0 := by
  let K := E ∪ leftTile x l a b
  have hK : IsClosed K := hEK.union (isClosed_Icc.prod isClosed_Icc)
  have hKx : K⊆Iic x ×ˢ (univ : Set ℝ) := by
    rintro p (h|h)
    · have H := (hE h).1
      change p.1≤x-l at H
      exact ⟨show p.1≤x by linarith,mem_univ _⟩
    · exact ⟨h.1.2,mem_univ _⟩
  have hT : rightTile x r c d = rect x c r (d-c) := by
    unfold rightTile rect
    congr 2
    ring
  have hmeet (s t : ℝ) (hsc : c≤s) (htd : t≤d) (hsa : a≤s) (htb : t≤b)
      (hmin : ∀ y, a≤y → y≤b → c≤y → y≤d → s≤y ∧ y≤t) :
      K∩rightTile x r c d=doorSpan x s t := by
    ext p
    constructor
    · rintro ⟨(hp|hp),hQ⟩
      · have H := (hE hp).1
        change p.1≤x-l at H
        have H' := hQ.1.1
        change x≤p.1 at H'
        linarith
      · exact ⟨le_antisymm hp.1.2 hQ.1.1,hmin _ hp.2.1 hp.2.2 hQ.2.1 hQ.2.2⟩
    · rintro ⟨hp,hy⟩
      change p.1=x at hp
      refine ⟨Or.inr ⟨⟨by linarith,by linarith⟩,hsa.trans hy.1,hy.2.trans htb⟩,
        ⟨⟨by linarith,by linarith⟩,hsc.trans hy.1,hy.2.trans htd⟩⟩
  have hopen (s t : ℝ) (hsc : c≤s) (htd : t≤d) (hsa : a≤s) (htb : t≤b) :
      door x s t⊆interior (K∪rightTile x r c d) := by
    refine (horizontal_open_join x l r s t hl hr).trans (interior_mono ?_)
    rintro p (hp|hp)
    · exact Or.inl (Or.inr ⟨hp.1,hsa.trans hp.2.1,hp.2.2.trans htb⟩)
    · exact Or.inr ⟨hp.1,hsc.trans hp.2.1,hp.2.2.trans htd⟩
  rcases hnest with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hmeet' := hmeet c d le_rfl le_rfl ha hb (fun y _ _ H₁ H₂ => ⟨H₁,H₂⟩)
    have hopen' := hopen c d le_rfl le_rfl ha hb
    have hende := right_band_limit_points x r c d hKx
    have hface := open_door_external_vertical hK hKx
      (fun z hz => ((hmeet'.symm ▸ hz) : z ∈ K∩rightTile x r c d).1)
    rw [hT] at hmeet' hopen' hende ⊢
    have hd : 0<d-c := sub_pos.mpr hCD
    simpa only [add_zero,add_sub_cancel] using
      (attach_rect_from_left (x:=x) (y:=c) (w:=r) (h:=d-c) (c:=0) (d:=d-c)
        hK hf hfR hr hd (Or.inr ⟨rfl,rfl⟩) hd (by simpa using hmeet')
        (by simpa using hface) (by simpa using hopen') (by simpa using hende)
        (by intro h; have H := h.1; change (f 0).1=x at H; linarith))
  · have hmeet' := hmeet a b ha.le hb.le le_rfl le_rfl (fun y H₁ H₂ _ _ => ⟨H₁,H₂⟩)
    have hopen' := hopen a b ha.le hb.le le_rfl le_rfl
    have hende := left_band_limit_points x l a b hl hE
      (L:=rightTile x r c d) (fun z hz => ⟨hz.1.1,mem_univ _⟩)
    have hface := open_door_external_vertical hK hKx
      (fun z hz => ((hmeet'.symm ▸ hz) : z ∈ K∩rightTile x r c d).1)
    rw [hT] at hmeet' hopen' hende ⊢
    have hd : 0<d-c := sub_pos.mpr hCD
    have H₁ : c+(a-c)=a := by ring
    have H₂ : c+(b-c)=b := by ring
    exact attach_rect_from_left hK hf hfR hr hd
      (Or.inl ⟨by linarith,by linarith⟩) (by linarith : a-c<b-c)
      (by simpa only [H₁,H₂] using hmeet') (by simpa only [H₁,H₂] using hface)
      (by simpa only [H₁,H₂] using hopen') (by simpa only [H₁,H₂] using hende)
      (by rw [H₁,H₂]; intro h; have H := h.1; change (f 0).1=x at H; linarith)

#print axioms chain_attach_one
end EndoJordan
