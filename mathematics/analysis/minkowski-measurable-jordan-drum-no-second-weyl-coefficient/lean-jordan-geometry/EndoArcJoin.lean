import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic
noncomputable section
namespace EndoJordan
open Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X]

def joinArc (b : ℝ) (f g : ℝ→X) (t : ℝ) : X := if t≤b then f t else g t

theorem joinArc_left {a b : ℝ} {f g : ℝ→X} :
    EqOn (joinArc b f g) f (Icc a b) := by
  intro t ht
  simp [joinArc,ht.2]

theorem joinArc_right {b c : ℝ} {f g : ℝ→X} (he : f b=g b) :
    EqOn (joinArc b f g) g (Icc b c) := by
  intro t ht
  by_cases h : t≤b
  · have ht' := le_antisymm h ht.1
    subst t
    simpa [joinArc] using he
  · simp [joinArc,h]

theorem simple_join_arc {a b c : ℝ} (ha : a≤b) (hc : b≤c)
    {f g : ℝ→X} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c))
    (he : f b=g b) (hi : InjOn f (Icc a b)) (hj : InjOn g (Icc b c))
    (hmeet : f '' Icc a b ∩ g '' Icc b c ⊆ {f b}) :
    ContinuousOn (joinArc b f g) (Icc a c) ∧ InjOn (joinArc b f g) (Icc a c) ∧
      joinArc b f g '' Icc a c = (f '' Icc a b) ∪ (g '' Icc b c) := by
  have T : Icc a b ∪ Icc b c = Icc a c := by
    ext x
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans hc⟩
      · exact ⟨ha.trans h.1,h.2⟩
    · intro h
      by_cases hx : x≤b
      · exact Or.inl ⟨h.1,hx⟩
      · exact Or.inr ⟨le_of_not_ge hx,h.2⟩
  have L := joinArc_left (a:=a) (b:=b) (f:=f) (g:=g)
  have R := joinArc_right (c:=c) he
  have J (x y : ℝ) (hx : x∈Icc a b) (hy : y∈Icc b c)
      (hxy : joinArc b f g x=joinArc b f g y) : x=y := by
    rw [L hx,R hy] at hxy
    have H : f x ∈ (f '' Icc a b) ∩ (g '' Icc b c) :=
      ⟨mem_image_of_mem f hx,⟨y,hy,hxy.symm⟩⟩
    have eq : f x=f b := hmeet H
    have xeq : x=b := hi hx ⟨ha,le_rfl⟩ eq
    have yeq : y=b := hj hy ⟨le_rfl,hc⟩ (hxy.symm.trans (eq.trans he))
    exact xeq.trans yeq.symm
  rw [← T]
  refine ⟨(hf.congr L).union_of_isClosed (hg.congr R) isClosed_Icc isClosed_Icc,?_,?_⟩
  · rintro x (hx|hx) y (hy|hy) hxy
    · exact hi hx hy (by simpa only [L hx,L hy] using hxy)
    · exact J x y hx hy hxy
    · exact (J y x hy hx hxy.symm).symm
    · exact hj hx hy (by simpa only [R hx,R hy] using hxy)
  · rw [image_union,L.image_eq,R.image_eq]

#print axioms simple_join_arc
end EndoJordan
