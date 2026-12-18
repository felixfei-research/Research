import EndoLoopComplement
noncomputable section
namespace EndoJordan
open Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem loop_exposed_door_arc {f : ℝ→X} (hf : simpleLoop f) {S : Set X}
    (hS : S⊆f '' Icc 0 1) (hC : IsCompact S) (hP : IsPreconnected S) (h0 : f 0∉S)
    {w z : X} (hw : w∈S) (hz : z∈S) {k : X→ℝ} (hk : Continuous k) (hki : InjOn k S)
    {c d : ℝ} (hr : k '' S=Icc c d) (hcd : c<d) (hkw : k w=c) (hkz : k z=d) :
    ∃ g : ℝ→X, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ g 0=w ∧ g 1=z ∧
      g '' Icc 0 1=(f '' Icc 0 1) \ (S \ {w,z}) := by
  obtain ⟨a,b,ha,hab,hb,hfS,hCut⟩ := loop_arc_location hf hS hC hP ⟨w,hw⟩ h0
  obtain ⟨hAB,Hends⟩ := coordinate_interval_arc_endpoints hf ha hab hb hfS hk hki hr hcd
  have hfa : f a∈S := hfS ▸ mem_image_of_mem f (show a∈Icc a b from ⟨le_rfl,hab⟩)
  have hfb : f b∈S := hfS ▸ mem_image_of_mem f (show b∈Icc a b from ⟨hab,le_rfl⟩)
  have hLR : (f a=w ∧ f b=z) ∨ (f a=z ∧ f b=w) := Hends.imp
    (fun H => ⟨hki hfa hw (H.1.trans hkw.symm),hki hfb hz (H.2.trans hkz.symm)⟩)
    (fun H => ⟨hki hfa hz (H.1.trans hkz.symm),hki hfb hw (H.2.trans hkw.symm)⟩)
  have hePair : ({w,z}:Set X)={f a,f b} := by
    rcases hLR with ⟨A,B⟩|⟨A,B⟩
    · rw [A,B]
    · rw [A,B]; ext p; simp [or_comm]
  have hloc : ∀ t∈Ico (0:ℝ) 1, f t∈S\({w,z}:Set X) ↔ t∈Ioo a b := by
    intro t ht
    by_cases ht₀ : t=0
    · subst t
      exact iff_of_false (fun h => h0 h.1) (by intro H; linarith [H.1])
    have ht' : t∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),ht.2⟩
    rw [mem_diff,hCut t ht']
    have hef : f t∈({w,z}:Set X) ↔ t=a ∨ t=b := by
      rw [hePair]
      have ha' : a∈Ico (0:ℝ) 1 := ⟨ha.le,hab.trans_lt hb⟩
      have hb' : b∈Ico (0:ℝ) 1 := ⟨ha.le.trans hab,hb⟩
      simp only [mem_insert_iff,mem_singleton_iff]
      exact ⟨fun H => H.imp (hf.2.1 ht ha') (hf.2.1 ht hb'),
        fun H => H.imp (congrArg f) (congrArg f)⟩
    rw [hef]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨lt_of_le_of_ne h1.1 (Ne.symm (fun h => h2 (Or.inl h))),
        lt_of_le_of_ne h1.2 (fun h => h2 (Or.inr h))⟩
    · intro H
      exact ⟨⟨H.1.le,H.2.le⟩,fun h => h.elim H.1.ne' H.2.ne⟩
  have hF : f '' (Icc b 1∪Icc 0 a)=(f '' Icc 0 1)\(S\({w,z}:Set X)) := by
    apply Subset.antisymm
    · rintro y ⟨t,ht,rfl⟩
      have tB : t∈Icc (0:ℝ) 1 := ht.elim
        (fun h => ⟨(ha.le.trans hab).trans h.1,h.2⟩)
        (fun h => ⟨h.1,h.2.trans (hab.trans hb.le)⟩)
      refine ⟨mem_image_of_mem f tB,?_⟩
      intro h
      by_cases e : t=1
      · subst t
        exact h0 (hf.2.2.symm ▸ h.1)
      · have H := (hloc t ⟨tB.1,lt_of_le_of_ne tB.2 e⟩).mp h
        exact ht.elim (fun t => H.2.not_ge t.1) (fun t => H.1.not_ge t.2)
    · rintro y ⟨⟨t,ht,rfl⟩,hN⟩
      by_cases ha' : t≤a
      · exact ⟨t,Or.inr ⟨ht.1,ha'⟩,rfl⟩
      · by_cases hb' : b≤t
        · exact ⟨t,Or.inl ⟨hb',ht.2⟩,rfl⟩
        · have hT : t∈Ioo a b := ⟨lt_of_not_ge ha',lt_of_not_ge hb'⟩
          exact (hN ((hloc t ⟨ht.1,hT.2.trans hb⟩).mpr hT)).elim
  obtain ⟨g,hg,hgi,hg0,hg1,himg⟩ := complementary_loop_arc hf ha hAB hb
  rcases hLR with ⟨A,B⟩|⟨A,B⟩
  · obtain ⟨g',hc',hi',hA',hB',hR'⟩ := reverse_arc hg hgi
    exact ⟨g',hc',hi',hA'.trans (hg1.trans A),hB'.trans (hg0.trans B),hR'.trans (himg.trans hF)⟩
  · exact ⟨g,hg,hgi,hg0.trans B,hg1.trans A,himg.trans hF⟩

#print axioms loop_exposed_door_arc
end EndoJordan
