import EndoAffineTile
import EndoHorizontalAttachment
noncomputable section
namespace EndoJordan
open Set
open scoped Topology

def doorSpan (x c d : ℝ) : Set Plane := {x} ×ˢ Icc c d

theorem translate_door (x y c d : ℝ) :
    translatePlane x y '' ({0}×ˢ Ioo c d) = door x (y+c) (y+d) := by
  ext p
  constructor
  · rintro ⟨z,⟨hx,hy⟩,rfl⟩
    change z.1=0 at hx
    change (z.1+x=x) ∧ (y+c<z.2+y ∧ z.2+y<y+d)
    exact ⟨by simp [hx],by linarith [hy.1],by linarith [hy.2]⟩
  · rintro ⟨hx,hy⟩
    change p.1=x at hx
    refine ⟨(0,p.2-y),⟨rfl,by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
    apply Prod.ext
    · change 0+x=p.1; simpa using hx.symm
    · change p.2-y+y=p.2
      ring

theorem rectangle_left_arc {x y w h c d : ℝ} (hw : 0<w) (hh : 0<h)
    (hc : 0<c ∧ d<h ∨ c=0 ∧ d=h) (hcd : c<d) :
    ∃ f : ℝ→Plane, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧
      f 0=(x,y+c) ∧ f 1=(x,y+d) ∧
      f '' Icc 0 1=frontier (rect x y w h) \ door x (y+c) (y+d) := by
  have R : ∃ f : ℝ→Plane, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧
      f 0=(0,c) ∧ f 1=(0,d) ∧ f '' Icc 0 1=frontier (rect 0 0 w h)\({0}×ˢ Ioo c d) := by
    rcases hc with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
    · obtain ⟨f,ha,hb,hF0,hF1,hF⟩ := same_arc_image_oriented (show (0:ℝ)<5 by norm_num)
        (leftDoorArc_continuous w h c d) (leftDoorArc_inj hw h₀ hcd h₁) zero_lt_one
      rw [leftDoorArc_start] at hF0
      rw [leftDoorArc_end] at hF1
      rw [leftDoorArc_range hw h₀ hcd h₁,doorTrace_frontier hw h₀.le hcd.le h₁.le] at hF
      exact ⟨f,ha,hb,hF0,hF1,hF⟩
    · subst c
      subst d
      obtain ⟨f,ha,hb,hF0,hF1,hF⟩ := same_arc_image_oriented (show (1:ℝ)<4 by norm_num)
        (fullDoorArc_continuous w h) (fullDoorArc_inj hw hh) zero_lt_one
      rw [fullDoor_endpoint_zero] at hF0
      rw [fullDoor_endpoint_one] at hF1
      rw [fullDoorArc_range hw hh,fullDoorTrace_eq_frontier hw hh] at hF
      exact ⟨f,ha,hb,hF0,hF1,hF⟩
  obtain ⟨g,hgc,hgi,hgA,hgB,hgR⟩ := R
  let e := translatePlane x y
  refine ⟨e ∘ g,e.continuous.comp_continuousOn hgc,e.injective.injOn.comp hgi (mapsTo_range g _),?_,?_,?_⟩
  · change e (g 0)=(x,y+c)
    rw [hgA]
    change (0+x,c+y)=(x,y+c)
    simp [add_comm]
  · change e (g 1)=(x,y+d)
    rw [hgB]
    change (0+x,d+y)=(x,y+d)
    simp [add_comm]
  · calc
      _ = e '' (g '' Icc 0 1) := (image_image e g _).symm
      _ = _ := by
        rw [hgR,image_diff e.injective,e.image_frontier,translate_rect,translate_door]

theorem doorSpan_diff_ends (x c d : ℝ) :
    doorSpan x c d \ ({(x,c),(x,d)} : Set Plane) = door x c d := by
  ext p
  rcases p with ⟨a,b⟩
  simp only [doorSpan,door,mem_diff,mem_prod,mem_singleton_iff,mem_Icc,mem_Ioo,mem_insert_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨rfl,u,v⟩,hn⟩
    exact ⟨rfl,lt_of_le_of_ne u (fun h => hn (Or.inl ⟨rfl,h.symm⟩)),
       lt_of_le_of_ne v (fun h => hn (Or.inr ⟨rfl,h⟩))⟩
  · rintro ⟨rfl,u,v⟩
    exact ⟨⟨rfl,u.le,v.le⟩,fun H => H.elim (fun h => u.ne' h.2) (fun h => v.ne h.2)⟩

theorem attach_rect_from_left {K : Set Plane} {f : ℝ→Plane} {x y w h c d : ℝ}
    (hK : IsClosed K) (hf : simpleLoop f) (hfR : f '' Icc 0 1=frontier K)
    (hw : 0<w) (hh : 0<h) (hc : 0<c ∧ d<h ∨ c=0 ∧ d=h) (hcd : c<d)
    (hmeet : K∩rect x y w h=doorSpan x (y+c) (y+d))
    (hface : doorSpan x (y+c) (y+d)⊆frontier K)
    (hop : door x (y+c) (y+d)⊆interior (K∪rect x y w h))
    (hend : doorEnds x (y+c) (y+d)⊆(interior (K∪rect x y w h))ᶜ)
    (h0 : f 0∉doorSpan x (y+c) (y+d)) :
    ∃ F, simpleLoop F ∧ F '' Icc 0 1=frontier (K∪rect x y w h) ∧ F 0=f 0 := by
  let S := doorSpan x (y+c) (y+d)
  let W := door x (y+c) (y+d)
  have hc' : y+c < y+d := add_lt_add_left hcd _
  have hCS : IsCompact S := isCompact_singleton.prod isCompact_Icc
  have hPS : IsPreconnected S := isPreconnected_singleton.prod isPreconnected_Icc
  have HL : (x,y+c) ∈ S := ⟨rfl,le_rfl,hc'.le⟩
  have HR : (x,y+d) ∈ S := ⟨rfl,hc'.le,le_rfl⟩
  have hk : InjOn Prod.snd S := by
    intro p hp p' hp' he
    have h₁ : p.1=x := hp.1
    have h₂ : p'.1=x := hp'.1
    exact Prod.ext (h₁.trans h₂.symm) he
  have hkR : Prod.snd '' S = Icc (y+c) (y+d) := by
    ext t
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp.2
    · intro h
      exact ⟨(x,t),⟨rfl,h⟩,rfl⟩
  have hU : S = W ∪ doorEnds x (y+c) (y+d) := by
    change doorSpan x (y+c) (y+d) = door x (y+c) (y+d) ∪ _
    rw [← doorSpan_diff_ends]
    exact (diff_union_of_subset (by
      rintro p (rfl|rfl)
      · exact HL
      · exact HR)).symm
  obtain ⟨g,hg,hgi,hgA,hgB,hgR⟩ := rectangle_left_arc hw hh hc hcd
  have hFr := frontier_union_door hK (isClosed_rect x y w h) (hmeet.trans hU) hop hend
  exact splice_at_door hK (isClosed_rect x y w h) hf hfR h0 hface hCS hPS hmeet
    (doorSpan_diff_ends x _ _).symm HL HR continuous_snd hk hkR hc' rfl rfl hg hgi hgA hgB hgR hFr

#print axioms attach_rect_from_left
end EndoJordan
