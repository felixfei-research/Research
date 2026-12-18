import EndoRectangleLoop
import EndoReanchor
noncomputable section
namespace EndoJordan
open Set
open scoped Topology

def translatePlane (x y : ℝ) : Plane ≃ₜ Plane :=
  Homeomorph.addRight (x,y)

theorem translate_rect (x y w h : ℝ) :
    translatePlane x y '' rect 0 0 w h=rect x y w h := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    simp only [rect,mem_prod,mem_Icc,zero_add] at hz
    change (x≤z.1+x ∧ z.1+x≤x+w) ∧ (y≤z.2+y ∧ z.2+y≤y+h)
    exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  · rintro ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
    change x≤p.1 at ha
    change p.1≤x+w at hb
    change y≤p.2 at hc
    change p.2≤y+h at hd
    refine ⟨(p.1-x,p.2-y),?_,?_⟩
    · simp only [rect,mem_prod,mem_Icc,zero_add,Prod.fst,Prod.snd]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · apply Prod.ext
      · change p.1-x+x=p.1; ring
      · change p.2-y+y=p.2; ring

theorem rectangle_loop_at {x y w h : ℝ} (hw : 0<w) (hh : 0<h) :
    ∃ f : ℝ→Plane, simpleLoop f ∧ f '' Icc 0 1=frontier (rect x y w h) ∧ f 0=(x,y) := by
  obtain ⟨f,hf,hIm⟩ := rectangle_loop_zero hw hh
  let e := translatePlane x y
  have hR : (e ∘ f) '' Icc 0 1=frontier (rect x y w h) := by
    calc
      _ = e '' (f '' Icc 0 1) := (image_image e f _).symm
      _ = _ := by rw [hIm,e.image_frontier,translate_rect]
  have hC : simpleLoop (e ∘ f) :=
    ⟨e.continuous.comp_continuousOn hf.1,e.injective.injOn.comp hf.2.1 (mapsTo_range f _),
      congrArg e hf.2.2⟩
  have hp : (x,y)∈frontier (rect x y w h) := by
    rw [(isClosed_rect x y w h).frontier_eq]
    refine ⟨⟨⟨le_rfl,le_add_of_nonneg_right hw.le⟩,le_rfl,le_add_of_nonneg_right hh.le⟩,?_⟩
    simp only [rect,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo,Prod.fst,Prod.snd,lt_self_iff_false,false_and,not_false_eq_true]
  obtain ⟨g,hg,hG,h0⟩ := loop_reanchor hC (hR.symm ▸ hp)
  exact ⟨g,hg,hG.trans hR,h0⟩

#print axioms rectangle_loop_at
end EndoJordan
