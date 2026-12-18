import EndoLoopCut
noncomputable section
namespace EndoJordan
open Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X]

theorem continuous_injective_interval_endpoints {a b c d : ℝ} {f : ℝ→ℝ}
    (hab : a≤b) (hcd : c<d) (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hR : f '' Icc a b = Icc c d) :
    (a<b) ∧ ((f a=c ∧ f b=d) ∨ (f a=d ∧ f b=c)) := by
  have hA : a∈Icc a b := ⟨le_rfl,hab⟩
  have hB : b∈Icc a b := ⟨hab,le_rfl⟩
  have hFa : f a∈Icc c d := hR ▸ mem_image_of_mem _ hA
  have hFb : f b∈Icc c d := hR ▸ mem_image_of_mem _ hB
  obtain ⟨t,ht,hT⟩ : c∈f '' Icc a b := hR.symm ▸ (show c∈Icc c d from ⟨le_rfl,hcd.le⟩)
  obtain ⟨s,hs,hS⟩ : d∈f '' Icc a b := hR.symm ▸ (show d∈Icc c d from ⟨hcd.le,le_rfl⟩)
  have HAB : a<b := by
    by_contra! H
    have e : a=b := le_antisymm hab H
    have Ht : t=a := le_antisymm (ht.2.trans_eq e.symm) ht.1
    have Hs : s=a := le_antisymm (hs.2.trans_eq e.symm) hs.1
    exact hcd.ne (hT.symm.trans ((congrArg f (Ht.trans Hs.symm)).trans hS))
  refine ⟨HAB,?_⟩
  rcases hf.strictMonoOn_of_injOn_Icc' hab hi with h|h
  · have hc : f a≤f t := h.monotoneOn hA ht ht.1
    have hd : f s≤f b := h.monotoneOn hs hB hs.2
    exact Or.inl ⟨le_antisymm (hc.trans_eq hT) hFa.1,
       le_antisymm hFb.2 (hS.symm.trans_le hd)⟩
  · have hd : f s≤f a := h.antitoneOn hA hs hs.1
    have hc : f b≤f t := h.antitoneOn ht hB ht.2
    exact Or.inr ⟨le_antisymm hFa.2 (hS.symm.trans_le hd),
      le_antisymm (hc.trans_eq hT) hFb.1⟩

theorem coordinate_interval_arc_endpoints [T2Space X] {S : Set X} {f : ℝ→X}
    (hf : simpleLoop f) {a b c d : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1)
    (hS : f '' Icc a b = S) {k : X→ℝ} (hk : Continuous k)
    (hi : InjOn k S) (hr : k '' S=Icc c d) (hcd : c<d) :
    a<b ∧ ((k (f a)=c ∧ k (f b)=d) ∨ (k (f a)=d ∧ k (f b)=c)) := by
  have hM : MapsTo f (Icc a b) S := by
    intro x hx
    rw [← hS]
    exact mem_image_of_mem _ hx
  have hsub : Icc a b⊆Ico 0 1 := fun t ht => ⟨ha.le.trans ht.1,ht.2.trans_lt hb⟩
  apply continuous_injective_interval_endpoints hab hcd
    (hk.comp_continuousOn (hf.1.mono (hsub.trans Ico_subset_Icc_self)))
    (hi.comp (hf.2.1.mono hsub) hM)
  calc
    (k ∘ f) '' Icc a b = k '' (f '' Icc a b) := (image_image k f _).symm
    _ = Icc c d := by rw [hS,hr]

#print axioms coordinate_interval_arc_endpoints
end EndoJordan
