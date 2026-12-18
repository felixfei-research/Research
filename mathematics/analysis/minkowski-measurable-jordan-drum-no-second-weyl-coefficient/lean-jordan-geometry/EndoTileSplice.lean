import EndoDoorEndpoint
noncomputable section
namespace EndoJordan
open Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem same_arc_image_oriented {X : Type*} [TopologicalSpace X] {g : ℝ→X} {u v : ℝ}
    (huv : u<v) (hc : ContinuousOn g (Icc u v)) (hi : InjOn g (Icc u v))
    {a b : ℝ} (hab : a<b) :
    ∃ h, ContinuousOn h (Icc a b) ∧ InjOn h (Icc a b) ∧ h a=g u ∧ h b=g v ∧
      h '' Icc a b=g '' Icc u v := by
  let F : ℝ→ℝ := fun t => u+(t-a)*(v-u)/(b-a)
  have h₀ : F a=u := by simp [F]
  have h₁ : F b=v := by dsimp [F]; field_simp [ne_of_gt (sub_pos.mpr hab)]; ring
  have hm : StrictMono F := by
    intro s t H
    unfold F
    exact add_lt_add_left (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (sub_lt_sub_right H _) (sub_pos.mpr huv))
      (sub_pos.mpr hab)) _
  have hMf : MapsTo F (Icc a b) (Icc u v) :=
    fun t ht => ⟨h₀ ▸ hm.monotone ht.1,h₁ ▸ hm.monotone ht.2⟩
  have hF : Continuous F := by unfold F; fun_prop
  have hS : SurjOn F (Icc a b) (Icc u v) := by
    rw [← h₀,← h₁]
    exact intermediate_value_Icc hab.le hF.continuousOn
  refine ⟨g ∘ F,hc.comp hF.continuousOn hMf,hi.comp hm.injective.injOn hMf,?_,?_,?_⟩
  · simp [Function.comp_def,h₀]
  · simp [Function.comp_def,h₁]
  · calc
      (g ∘ F) '' Icc a b = g '' (F '' Icc a b) := (image_image g F _).symm
      _ = _ := by rw [hMf.image_subset.antisymm hS]

theorem reverse_arc {X : Type*} [TopologicalSpace X] {g : ℝ→X}
    (hc : ContinuousOn g (Icc 0 1)) (hi : InjOn g (Icc 0 1)) :
    ∃ h : ℝ→X, ContinuousOn h (Icc 0 1) ∧ InjOn h (Icc 0 1) ∧ h 0=g 1 ∧ h 1=g 0 ∧
      h '' Icc 0 1 = g '' Icc 0 1 := by
  let F : ℝ→ℝ := fun t => 1-t
  have hM : MapsTo F (Icc 0 1) (Icc 0 1) := fun x hx =>
    ⟨by dsimp [F]; linarith [hx.2],by dsimp [F]; linarith [hx.1]⟩
  have hMi : Function.Injective F := by intro a b h; dsimp [F] at h; linarith
  have he : F '' Icc 0 1 = Icc 0 1 := by
    apply hM.image_subset.antisymm
    intro x hx
    exact ⟨F x,hM hx,by dsimp [F]; ring⟩
  refine ⟨g ∘ F,hc.comp (by unfold F; fun_prop) hM,hi.comp hMi.injOn hM,?_,?_,?_⟩
  · simp [Function.comp_def,F]
  · simp [Function.comp_def,F]
  · calc
      (g ∘ F) '' Icc 0 1 = g '' (F '' Icc 0 1) := (image_image g F _).symm
      _ = _ := by rw [he]

/-- Replace the old frontier's full shared segment by the exposed complementary
arc of an attached cell. The protected old anchor is unchanged. -/
theorem splice_at_door {K L W S : Set X} {l r : X} {f g : ℝ→X} {k : X→ℝ} {c d : ℝ}
    (hc : IsClosed K) (hLc : IsClosed L)
    (hf : simpleLoop f) (hF : f '' Icc 0 1=frontier K) (h0 : f 0∉S)
    (hS : S⊆frontier K) (hCS : IsCompact S) (hPS : IsPreconnected S)
    (hKS : K∩L=S) (hW : W=S \ {l,r}) (hl : l∈S) (hr : r∈S)
    (hk : Continuous k) (hki : InjOn k S) (hkr : k '' S=Icc c d) (hcd : c<d)
    (hkl : k l=c) (hkr' : k r=d)
    (hg : ContinuousOn g (Icc 0 1)) (hgi : InjOn g (Icc 0 1))
    (hg0 : g 0=l) (hg1 : g 1=r)
    (hG : g '' Icc 0 1=frontier L \ W)
    (hFr : frontier (K∪L)=(frontier K∪frontier L) \ W) :
    ∃ F, simpleLoop F ∧ F '' Icc 0 1=frontier (K∪L) ∧ F 0=f 0 := by
  obtain ⟨a,b,ha,hab,hb,hfS,hCut⟩ := loop_arc_location hf (hF.symm ▸ hS) hCS hPS ⟨l,hl⟩ h0
  obtain ⟨hAB,Hends⟩ := coordinate_interval_arc_endpoints hf ha hab hb hfS hk hki hkr hcd
  have hfa : f a∈S := hfS ▸ mem_image_of_mem f (show a∈Icc a b from ⟨le_rfl,hab⟩)
  have hfb : f b∈S := hfS ▸ mem_image_of_mem f (show b∈Icc a b from ⟨hab,le_rfl⟩)
  have hLR : (f a=l ∧ f b=r) ∨ (f a=r ∧ f b=l) := Hends.imp
    (fun H => ⟨hki hfa hl (H.1.trans hkl.symm),hki hfb hr (H.2.trans hkr'.symm)⟩)
    (fun H => ⟨hki hfa hr (H.1.trans hkr'.symm),hki hfb hl (H.2.trans hkl.symm)⟩)
  have hloc : ∀ t∈Ico (0:ℝ) 1, f t∈W ↔ t∈Ioo a b := by
    intro t ht
    by_cases ht₀ : t=0
    · subst t
      exact iff_of_false (fun h => h0 ((hW ▸ h).1)) (by intro H; linarith [H.1])
    have ht' : t∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),ht.2⟩
    rw [hW,mem_diff,hCut t ht']
    have hef : f t∈({l,r}:Set X) ↔ t=a ∨ t=b := by
      have hABeq : ({l,r}:Set X)={f a,f b} := by
        rcases hLR with ⟨A,B⟩|⟨A,B⟩
        · rw [A,B]
        · rw [A,B]; ext p; simp [or_comm]
      rw [hABeq]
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
  have Hfix : f '' (Icc 0 a∪Icc b 1)=frontier K \ W := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      have tB : t∈Icc (0:ℝ) 1 := ht.elim
        (fun h => ⟨h.1,h.2.trans (hab.trans hb.le)⟩)
        (fun h => ⟨(ha.le.trans hab).trans h.1,h.2⟩)
      refine ⟨hF ▸ mem_image_of_mem f tB,?_⟩
      intro h
      by_cases e : t=1
      · subst t
        exact h0 ((hW ▸ (hf.2.2.symm ▸ h)).1)
      · have H := (hloc t ⟨tB.1,lt_of_le_of_ne tB.2 e⟩).mp h
        exact ht.elim (fun t => H.1.not_ge t.2) (fun t => H.2.not_ge t.1)
    · rintro ⟨hx,hN⟩
      obtain ⟨t,ht,rfl⟩ := hF.symm ▸ hx
      by_cases ha' : t≤a
      · exact ⟨t,Or.inl ⟨ht.1,ha'⟩,rfl⟩
      · by_cases hb' : b≤t
        · exact ⟨t,Or.inr ⟨hb',ht.2⟩,rfl⟩
        · have hT : t∈Ioo a b := ⟨lt_of_not_ge ha',lt_of_not_ge hb'⟩
          exact (hN ((hloc t ⟨ht.1,hT.2.trans hb⟩).mpr hT)).elim
  have hgAB : ∃ h, ContinuousOn h (Icc a b) ∧ InjOn h (Icc a b) ∧ h a=f a ∧ h b=f b ∧
      h '' Icc a b=frontier L\W := by
    rcases hLR with ⟨A,B⟩|⟨A,B⟩
    · obtain ⟨h,hc,hi,hA,hB,hR⟩ := same_arc_image_oriented zero_lt_one hg hgi hAB
      exact ⟨h,hc,hi,hA.trans (hg0.trans A.symm),hB.trans (hg1.trans B.symm),hR.trans hG⟩
    · obtain ⟨g',hc,hi,hA,hB,hR⟩ := reverse_arc hg hgi
      obtain ⟨h,hc',hi',hA',hB',hR'⟩ := same_arc_image_oriented zero_lt_one hc hi hAB
      exact ⟨h,hc',hi',hA'.trans (hA.trans (hg1.trans A.symm)),
        hB'.trans (hB.trans (hg0.trans B.symm)),hR'.trans (hR.trans hG)⟩
  obtain ⟨h,hCont,hInj,hA,hB,hImage⟩ := hgAB
  have hs : h '' Ioo a b ∩ f '' (Ico 0 a∪Ioo b 1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨⟨t,ht,rfl⟩,⟨s,hs,he⟩⟩
    have hs' : s∈Icc (0:ℝ) 1 := hs.elim (fun h => ⟨h.1,(h.2.trans (hab.trans_lt hb)).le⟩)
      (fun h => ⟨(ha.le.trans hab).trans h.1.le,h.2.le⟩)
    have h1 : f s ∈ frontier K := hF ▸ mem_image_of_mem f hs'
    have h2 : h t∈frontier L\W := hImage ▸ mem_image_of_mem h ⟨ht.1.le,ht.2.le⟩
    have htK : h t∈K := hc.closure_eq ▸ (frontier_subset_closure (he ▸ h1))
    have htL : h t∈L := hLc.closure_eq ▸ frontier_subset_closure h2.1
    have htS : h t∈S := hKS ▸ ⟨htK,htL⟩
    have htLR : h t=l ∨ h t=r := by
      by_contra h
      exact h2.2 (hW.symm ▸ ⟨htS,by simpa using h⟩)
    have htHar : h t=h a ∨ h t=h b := by
      rw [hA,hB]
      rcases hLR with ⟨A,B⟩|⟨A,B⟩
      · rwa [A,B]
      · simpa [A,B,or_comm] using htLR
    rcases htHar with e|e
    · exact ht.1.ne' (hInj ⟨ht.1.le,ht.2.le⟩ ⟨le_rfl,hab⟩ e)
    · exact ht.2.ne (hInj ⟨ht.1.le,ht.2.le⟩ ⟨hab,le_rfl⟩ e)
  obtain ⟨hf',hfIm⟩ := splice_simple_loop ha hAB hb hf hCont hInj hA hB hs
  refine ⟨replaceArc a b f h,hf',?_,by simp [replaceArc,ha.not_ge]⟩
  rw [hfIm,Hfix,hImage,hFr,union_diff_distrib]

#print axioms splice_at_door
end EndoJordan
