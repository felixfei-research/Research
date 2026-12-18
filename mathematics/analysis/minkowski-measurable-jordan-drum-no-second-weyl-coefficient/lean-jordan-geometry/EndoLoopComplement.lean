import EndoTileSplice
noncomputable section
namespace EndoJordan
open Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem loop_injective_through_one {f : ℝ→X} (hf : simpleLoop f) {b : ℝ} (hb : 0<b) :
    InjOn f (Icc b 1) := by
  intro t ht s hs he
  by_cases Ht : t=1 <;> by_cases Hs : s=1
  · exact Ht.trans Hs.symm
  · have Hs' : s∈Ico (0:ℝ) 1 := ⟨hb.le.trans hs.1,lt_of_le_of_ne hs.2 Hs⟩
    have H := hf.2.1 (show (0:ℝ)∈Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) Hs'
      (hf.2.2.trans (Ht ▸ he))
    exfalso; linarith [hs.1]
  · have Ht' : t∈Ico (0:ℝ) 1 := ⟨hb.le.trans ht.1,lt_of_le_of_ne ht.2 Ht⟩
    have H := hf.2.1 (show (0:ℝ)∈Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) Ht'
      (hf.2.2.trans (Hs ▸ he.symm))
    exfalso; linarith [ht.1]
  · exact hf.2.1 ⟨hb.le.trans ht.1,lt_of_le_of_ne ht.2 Ht⟩
      ⟨hb.le.trans hs.1,lt_of_le_of_ne hs.2 Hs⟩ he

theorem complementary_loop_arc {f : ℝ→X} (hf : simpleLoop f) {a b : ℝ}
    (ha : 0<a) (hAB : a<b) (hb : b<1) :
    ∃ g : ℝ→X, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
      g 0=f b ∧ g 1=f a ∧ g '' Icc 0 1=f '' (Icc b 1 ∪ Icc 0 a) := by
  let Q := fun t : ℝ => f (t-1)
  have hM : MapsTo (fun t : ℝ => t-1) (Icc 1 (1+a)) (Icc 0 a) := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hS : SurjOn (fun t : ℝ => t-1) (Icc 1 (1+a)) (Icc 0 a) := by
    intro t ht
    exact ⟨1+t,⟨by linarith [ht.1],by linarith [ht.2]⟩,by ring⟩
  have hi : Icc (0:ℝ) a ⊆ Ico 0 1 := fun t ht => ⟨ht.1,ht.2.trans_lt (hAB.trans hb)⟩
  have hsep : f '' Icc b 1 ∩ Q '' Icc 1 (1+a) ⊆ {f 1} := by
    rintro z ⟨⟨t,ht,rfl⟩,⟨s,hs,he⟩⟩
    by_cases e : t=1
    · exact congrArg f e
    · have t' : t∈Ico (0:ℝ) 1 := ⟨(ha.le.trans hAB.le).trans ht.1,lt_of_le_of_ne ht.2 e⟩
      have eq := hf.2.1 (hi (hM hs)) t' he
      have H := (hM hs).2
      change s-1≤a at H
      change s-1=t at eq
      exfalso
      linarith [ht.1]
  have hC : ContinuousOn Q (Icc 1 (1+a)) :=
    (hf.1.mono (hi.trans Ico_subset_Icc_self)).comp (by fun_prop) hM
  have hInj : InjOn Q (Icc 1 (1+a)) := by
    intro x hx y hy H
    have E := hf.2.1 (hi (hM hx)) (hi (hM hy)) H
    change x-1=y-1 at E
    linarith
  have e : f 1=Q 1 := by simp [Q,hf.2.2]
  obtain ⟨hc,hi',hr⟩ := simple_join_arc hb.le (le_add_of_nonneg_right ha.le)
    (hf.1.mono (Icc_subset_Icc_left (ha.le.trans hAB.le))) hC e
    (loop_injective_through_one hf (ha.trans hAB)) hInj hsep
  obtain ⟨g,hgc,hgi,hA,hB,hRg⟩ := same_arc_image_oriented (show b<1+a by linarith)
    hc hi' zero_lt_one
  have eqQ : Q '' Icc 1 (1+a)=f '' Icc 0 a := by
    change (f ∘ fun t : ℝ => t-1) '' Icc 1 (1+a)=_
    calc
      _ = f '' ((fun t : ℝ => t-1) '' Icc 1 (1+a)) := (image_image f (fun t : ℝ => t-1) _).symm
      _ = _ := by rw [hM.image_subset.antisymm hS]
  rw [hr,eqQ,← image_union] at hRg
  refine ⟨g,hgc,hgi,?_,?_,hRg⟩
  · simpa [joinArc,hb.le] using hA
  · simpa [joinArc,show ¬1+a≤1 by linarith,Q] using hB

#print axioms complementary_loop_arc
end EndoJordan
