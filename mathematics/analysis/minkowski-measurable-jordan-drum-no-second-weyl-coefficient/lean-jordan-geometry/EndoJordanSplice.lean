import EndoArcJoin
noncomputable section
namespace EndoJordan
open Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X]

def simpleLoop (f : ℝ→X) : Prop :=
   ContinuousOn f (Icc 0 1) ∧ InjOn f (Ico 0 1) ∧ f 0=f 1

def replaceArc (a b : ℝ) (f g : ℝ→X) (t : ℝ) : X :=
  if t∈Icc a b then g t else f t

theorem splice_simple_loop {f g : ℝ→X} {a b : ℝ} (ha : 0<a) (hab : a<b) (hb : b<1)
    (hf : simpleLoop f)
    (hg : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (hA : g a=f a) (hB : g b=f b)
    (hsep : g '' Ioo a b ∩ f '' (Ico 0 a ∪ Ioo b 1) = ∅) :
    simpleLoop (replaceArc a b f g) ∧
      replaceArc a b f g '' Icc 0 1 =
        f '' (Icc 0 a ∪ Icc b 1) ∪ g '' Icc a b := by
  classical
  let R := replaceArc a b f g
  have H₁ : EqOn R f (Icc 0 a) := by
    intro t ht
    by_cases he : t=a
    · subst t
      simp [R,replaceArc,hab.le,hA]
    · have hh : t<a := lt_of_le_of_ne ht.2 he
      simp [R,replaceArc,hh.not_ge]
  have H₂ : EqOn R g (Icc a b) := by
    intro t ht
    simp [R,replaceArc,ht]
  have H₃ : EqOn R f (Icc b 1) := by
    intro t ht
    by_cases he : t=b
    · subst t
      simp [R,replaceArc,hab.le,hB]
    · have hh : b<t := lt_of_le_of_ne ht.1 (Ne.symm he)
      simp [R,replaceArc,hh.not_ge]
  have cover : (Icc 0 a ∪ Icc a b) ∪ Icc b 1 = Icc (0:ℝ) 1 := by
    ext t
    simp only [mem_union,mem_Icc]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨h.1,by linarith [h.2]⟩
      · exact ⟨by linarith [h.1],by linarith [h.2]⟩
      · exact ⟨by linarith [h.1],h.2⟩
    · intro h
      by_cases h₁ : t≤a
      · exact Or.inl (Or.inl ⟨h.1,h₁⟩)
      · by_cases h₂ : t≤b
        · exact Or.inl (Or.inr ⟨le_of_not_ge h₁,h₂⟩)
        · exact Or.inr ⟨le_of_not_ge h₂,h.2⟩
  have cont : ContinuousOn R (Icc 0 1) := by
    rw [← cover]
    have F₁ := (hf.1.mono (Icc_subset_Icc_right (show a≤1 by linarith))).congr H₁
    have F₃ := (hf.1.mono (Icc_subset_Icc_left (show 0≤b by linarith))).congr H₃
    exact (F₁.union_of_isClosed (hg.congr H₂) isClosed_Icc isClosed_Icc).union_of_isClosed
      F₃ (isClosed_Icc.union isClosed_Icc) isClosed_Icc
  have outer (t : ℝ) (ht : t∈Ico 0 1) (hn : t∉Ioo a b) : R t=f t := by
    have tn : t≤a ∨ b≤t := by
      by_contra! h
      exact hn h
    exact tn.elim (fun hh => H₁ ⟨ht.1,hh⟩) (fun hh => H₃ ⟨hh,ht.2.le⟩)
  have mixed (s t : ℝ) (hs : s∈Ioo a b) (ht : t∈Ico 0 1)
      (ht' : t∉Ioo a b) (e : R s=R t) : s=t := by
    rw [H₂ (Ioo_subset_Icc_self hs),outer t ht ht'] at e
    by_cases ha' : t=a
    · subst t
      exact hi (Ioo_subset_Icc_self hs) ⟨le_rfl,hab.le⟩ (e.trans hA.symm)
    · by_cases hb' : t=b
      · subst t
        exact hi (Ioo_subset_Icc_self hs) ⟨hab.le,le_rfl⟩ (e.trans hB.symm)
      · have H : t∈Ico 0 a ∪ Ioo b 1 := by
          by_cases t₁ : t<a
          · exact Or.inl ⟨ht.1,t₁⟩
          · have hatt : a<t := lt_of_le_of_ne (le_of_not_gt t₁) (Ne.symm ha')
            have bt : b<t := lt_of_le_of_ne (le_of_not_gt (fun k => ht' ⟨hatt,k⟩)) (Ne.symm hb')
            exact Or.inr ⟨bt,ht.2⟩
        have H' : g s∈g '' Ioo a b ∩ f '' (Ico 0 a ∪ Ioo b 1) :=
          ⟨mem_image_of_mem g hs,⟨t,H,e.symm⟩⟩
        rw [hsep] at H'
        exact H'.elim
  have inj : InjOn R (Ico 0 1) := by
    intro s hs t ht e
    by_cases Hs : s∈Ioo a b <;> by_cases Ht : t∈Ioo a b
    · rw [H₂ (Ioo_subset_Icc_self Hs),H₂ (Ioo_subset_Icc_self Ht)] at e
      exact hi (Ioo_subset_Icc_self Hs) (Ioo_subset_Icc_self Ht) e
    · exact mixed s t Hs ht Ht e
    · exact (mixed t s Ht hs Hs e.symm).symm
    · exact hf.2.1 hs ht (by simpa only [outer _ hs Hs,outer _ ht Ht] using e)
  have e0 : R 0=R 1 := by
    rw [H₁ ⟨le_rfl,ha.le⟩,H₃ ⟨hb.le,le_rfl⟩,hf.2.2]
  refine ⟨⟨cont,inj,e0⟩,?_⟩
  change R '' Icc 0 1 = _
  rw [← cover, image_union,image_union,image_union,H₁.image_eq,H₂.image_eq,H₃.image_eq]
  ext t
  simp only [mem_union]
  tauto

#print axioms splice_simple_loop
end EndoJordan
