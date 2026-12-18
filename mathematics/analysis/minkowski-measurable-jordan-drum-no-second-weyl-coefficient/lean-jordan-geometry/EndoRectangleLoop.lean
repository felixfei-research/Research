import EndoFullDoorArc
import EndoTileSplice
import EndoTwoRayLoop
noncomputable section
namespace EndoJordan
open Set
open scoped Topology

theorem fullDoorTrace_eq_frontier {w h : ℝ} (hw : 0<w) (hh : 0<h) :
    fullDoorTrace w h = frontier (rect 0 0 w h) \ ({0} ×ˢ Ioo 0 h) := by
  have H := doorTrace_frontier hw (show (0:ℝ)≤0 from le_rfl) hh.le (le_refl h)
  rw [← H]
  ext z
  simp only [fullDoorTrace,doorTrace,Icc_self,mem_union,mem_prod,mem_singleton_iff]
  constructor
  · rintro ((a|b)|c)
    · exact Or.inl (Or.inl (Or.inl (Or.inr a)))
    · exact Or.inl (Or.inl (Or.inr b))
    · exact Or.inl (Or.inr c)
  · rintro ((((a|b)|c)|d)|e)
    · exact Or.inl (Or.inl ⟨⟨a.1.ge,by linarith [a.1]⟩,a.2⟩)
    · exact Or.inl (Or.inl b)
    · exact Or.inl (Or.inr c)
    · exact Or.inr d
    · exact Or.inr ⟨⟨e.1.ge,by linarith [e.1]⟩,e.2⟩

theorem rectangle_loop_zero {w h : ℝ} (hw : 0<w) (hh : 0<h) :
    ∃ f : ℝ→Plane, simpleLoop f ∧ f '' Icc 0 1=frontier (rect 0 0 w h) := by
  obtain ⟨f,hc,hi,hA,hB,hf⟩ := same_arc_image_oriented (show (1:ℝ)<4 by norm_num)
    (fullDoorArc_continuous w h) (fullDoorArc_inj hw hh) (show (0:ℝ)<1 from zero_lt_one)
  rw [fullDoor_endpoint_zero] at hA
  rw [fullDoor_endpoint_one] at hB
  rw [fullDoorArc_range hw hh] at hf
  let g := fun t : ℝ => ((0:ℝ),h*t)
  have hg : ContinuousOn g (Icc 0 1) := by unfold g; fun_prop
  have hi' : InjOn g (Icc 0 1) := by
    intro a _ b _ e
    have H := congrArg Prod.snd e
    dsimp [g] at H
    exact mul_left_cancel₀ hh.ne' H
  have Rg : g '' Icc 0 1=({0} ×ˢ Icc 0 h) := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨rfl,mul_nonneg hh.le ht.1,by simpa using mul_le_mul_of_nonneg_left ht.2 hh.le⟩
    · rintro ⟨hx,hy⟩
      refine ⟨z.2/h,⟨div_nonneg hy.1 hh.le,(div_le_iff₀ hh).mpr (by simpa using hy.2)⟩,?_⟩
      apply Prod.ext
      · exact hx.symm
      · dsimp [g]; field_simp
  have hF : f '' Icc 0 1 ∩ g '' Icc 0 1⊆{f 0,f 1} := by
    rw [hf,Rg,hA,hB]
    rintro z ⟨(⟨a,h⟩|⟨a,h⟩)|⟨a,h⟩,⟨x,y⟩⟩
    · exact Or.inl (Prod.ext x h)
    · exfalso
      change z.1=w at a
      change z.1=0 at x
      linarith
    · exact Or.inr (Prod.ext x h)
  obtain ⟨F,hF',H⟩ := simple_loop_of_two_arcs hc hg hi hi' (by simp [hA,g]) (by simp [hB,g]) hF
  refine ⟨F,hF',?_⟩
  rw [H,hf,Rg,fullDoorTrace_eq_frontier hw hh]
  apply Subset.antisymm
  · rintro p (hp|hp)
    · exact hp.1
    · rw [(isClosed_rect 0 0 w h).frontier_eq]
      rcases hp with ⟨hx,hy⟩
      change p.1=0 at hx
      refine ⟨⟨⟨hx.ge,by linarith⟩,?_⟩,?_⟩
      · simpa using hy
      · simp only [rect,interior_prod_eq,interior_Icc,zero_add]
        intro H
        have h := H.1.1
        change (0:ℝ)<p.1 at h
        linarith
  · intro p hp
    by_cases h : p∈({0} ×ˢ Ioo 0 h : Set Plane)
    · exact Or.inr ⟨h.1,h.2.1.le,h.2.2.le⟩
    · exact Or.inl ⟨hp,h⟩

#print axioms rectangle_loop_zero
end EndoJordan
