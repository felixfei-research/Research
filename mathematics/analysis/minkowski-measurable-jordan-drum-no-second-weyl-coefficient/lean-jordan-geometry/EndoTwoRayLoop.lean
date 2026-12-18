import EndoRayCompactify
noncomputable section
namespace EndoJordan
open Set Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X]

theorem simple_loop_of_two_arcs {f g : ℝ→X}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfi : InjOn f (Icc 0 1)) (hgi : InjOn g (Icc 0 1))
    (h0 : f 0=g 0) (h1 : f 1=g 1)
    (hsep : f '' Icc 0 1 ∩ g '' Icc 0 1 ⊆ {f 0,f 1}) :
    ∃ F, simpleLoop F ∧ F '' Icc 0 1=f '' Icc 0 1 ∪ g '' Icc 0 1 := by
  let b : ℝ := 1/2
  let L := fun t : ℝ => f (2*t)
  let R := fun t : ℝ => g (2-2*t)
  let F := joinArc b L R
  have hL : MapsTo (fun t : ℝ => 2*t) (Icc 0 b) (Icc 0 1) := by
    intro t ht
    have H := ht.2
    dsimp [b] at H
    exact ⟨by linarith [ht.1],by linarith⟩
  have hR : MapsTo (fun t : ℝ => 2-2*t) (Icc b 1) (Icc 0 1) := by
    intro t ht
    have H := ht.1
    dsimp [b] at H
    exact ⟨by linarith [ht.2],by linarith⟩
  have he : L b=R b := by norm_num [L,R,b,h1]
  have EL : EqOn F L (Icc 0 b) := joinArc_left
  have ER : EqOn F R (Icc b 1) := joinArc_right he
  have hImL : L '' Icc 0 b=f '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,hL ht,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      refine ⟨s/2,⟨by linarith [hs.1],by dsimp [b]; linarith [hs.2]⟩,?_⟩
      exact congrArg f (by ring)
  have hImR : R '' Icc b 1=g '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨_,hR ht,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      refine ⟨1-s/2,⟨by dsimp [b]; linarith [hs.2],by linarith [hs.1]⟩,?_⟩
      exact congrArg g (by ring)
  have hb0 : 0≤b := by norm_num [b]
  have hb1 : b≤1 := by norm_num [b]
  have hUnion : Icc 0 b ∪ Icc b 1 = Icc 0 1 := by
    ext t
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hb1⟩
      · exact ⟨hb0.trans h.1,h.2⟩
    · intro h
      rcases le_total t b with H|H
      · exact Or.inl ⟨h.1,H⟩
      · exact Or.inr ⟨H,h.2⟩
  refine ⟨F,⟨?_,?_,?_⟩,?_⟩
  · rw [← hUnion]
    exact ((hf.comp (by fun_prop) hL).congr EL).union_of_isClosed
      ((hg.comp (by fun_prop) hR).congr ER) isClosed_Icc isClosed_Icc
  · intro a ha c hc h
    have cross (x y : ℝ) (hx : x∈Icc 0 b) (hy : y∈Icc b 1) (hy' : y<1)
        (hxy : F x=F y) : x=y := by
      rw [EL hx, ER hy] at hxy
      have hmem : L x ∈ f '' Icc 0 1 ∩ g '' Icc 0 1 := ⟨⟨_,hL hx,rfl⟩,⟨_,hR hy,hxy.symm⟩⟩
      have h' : L x=f 0 ∨ L x=f 1 := by simpa using hsep hmem
      rcases h' with h'|h'
      · have H : 2-2*y=0 := hgi (hR hy) (by norm_num) (hxy.symm.trans (h'.trans h0))
        linarith
      · have Hx : 2*x=1 := hfi (hL hx) (by norm_num) h'
        have Hy : 2-2*y=1 := hgi (hR hy) (by norm_num) (hxy.symm.trans (h'.trans h1))
        linarith
    by_cases ha' : a≤b <;> by_cases hc' : c≤b
    · have ha'' : a∈Icc 0 b := ⟨ha.1,ha'⟩
      have hc'' : c∈Icc 0 b := ⟨hc.1,hc'⟩
      rw [EL ha'',EL hc''] at h
      have H := hfi (hL ha'') (hL hc'') h
      linarith
    · exact cross a c ⟨ha.1,ha'⟩ ⟨le_of_not_ge hc',hc.2.le⟩ hc.2 h
    · exact (cross c a ⟨hc.1,hc'⟩ ⟨le_of_not_ge ha',ha.2.le⟩ ha.2 h.symm).symm
    · have ha'' : a∈Icc b 1 := ⟨le_of_not_ge ha',ha.2.le⟩
      have hc'' : c∈Icc b 1 := ⟨le_of_not_ge hc',hc.2.le⟩
      rw [ER ha'',ER hc''] at h
      have H := hgi (hR ha'') (hR hc'') h
      linarith
  · rw [EL (show (0:ℝ)∈Icc 0 b from ⟨le_rfl,hb0⟩),ER (show (1:ℝ)∈Icc b 1 from ⟨hb1,le_rfl⟩)]
    norm_num [L,R,h0]
  · rw [←hUnion,image_union,EL.image_eq,ER.image_eq,hImL,hImR,hUnion]

#print axioms simple_loop_of_two_arcs
end EndoJordan
