import EndoLoopDoorCut
noncomputable section
namespace EndoJordan
open Set Topology
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem arc_interval_location {f : ℝ→X} {S : Set X}
    (hF : ContinuousOn f (Icc 0 1)) (hI : InjOn f (Icc 0 1))
    (hS : S⊆f '' Icc 0 1) (hC : IsCompact S) (hP : IsPreconnected S)
    (hne : S.Nonempty) (h0 : f 0∉S) (h1 : f 1∉S) :
    ∃ a b, 0<a ∧ a≤b ∧ b<1 ∧ f '' Icc a b=S ∧
      ∀ t∈Icc (0:ℝ) 1, (f t∈S ↔ t∈Icc a b) := by
  let g : Icc (0:ℝ) 1 → X := fun t => f t.val
  let T := g ⁻¹' S
  let V := (Subtype.val : Icc (0:ℝ) 1 → ℝ) '' T
  letI : CompactSpace (Icc (0:ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have Srange : S ⊆ range g := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := hS hx
    exact ⟨⟨t,ht⟩,rfl⟩
  have hTI : g '' T=S := image_preimage_eq_of_subset Srange
  have gc : Continuous g := continuousOn_iff_continuous_restrict.mp hF
  have gi : Function.Injective g := fun p q h => Subtype.ext (hI p.property q.property h)
  have gCl : IsClosedEmbedding g :=
    IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
      ⟨gc,gi,(fun _ hs => (hs.isCompact.image gc).isClosed)⟩
  have e : IsEmbedding g := gCl.isEmbedding
  have hVC : IsCompact V := ((e.isCompact_iff).mpr (hTI.symm ▸ hC)).image continuous_subtype_val
  have hVP : IsPreconnected V :=
    (e.isInducing.isPreconnected_image.mp (hTI.symm ▸ hP)).image _ continuous_subtype_val.continuousOn
  have hVN : V.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨t,ht⟩ := Srange hx
    exact ⟨t.val,t,show g t∈S by rw [ht]; exact hx,rfl⟩
  let a := sInf V
  let b := sSup V
  have ha := hVC.isLeast_sInf hVN
  have hb := hVC.isGreatest_sSup hVN
  have hVsub : V⊆Ioo 0 1 := by
    rintro t ⟨x,hx,rfl⟩
    have Hx : f x.val∈S := hx
    exact ⟨lt_of_le_of_ne x.property.1 (fun H => h0 (H.symm ▸ Hx)),
      lt_of_le_of_ne x.property.2 (fun H => h1 (H ▸ Hx))⟩
  have EV : V=Icc a b := by
    have h₁ : V ⊆ Icc a b := fun t ht => ⟨ha.2 ht,hb.2 ht⟩
    exact h₁.antisymm (hVP.ordConnected.out ha.1 hb.1)
  have hVF : f '' V = S := by
    rw [image_image]
    exact hTI
  rw [EV] at hVF
  refine ⟨a,b,(hVsub ha.1).1,ha.2 hb.1,(hVsub hb.1).2,hVF,?_⟩
  intro t ht
  constructor
  · intro H
    rw [← EV]
    exact ⟨⟨t,ht⟩,H,rfl⟩
  · intro H
    rw [← hVF]
    exact mem_image_of_mem _ H

def arcEndpoints (f : ℝ→X) (a b : X) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧ f 0=a ∧ f 1=b

theorem split_arc_at_door {f : ℝ→X} {u v : X} (hf : arcEndpoints f u v)
    {S : Set X} (hS : S⊆f '' Icc 0 1) (hC : IsCompact S) (hP : IsPreconnected S)
    (hf0 : u∉S) (hf1 : v∉S) {l r : X} (hl : l∈S) (hr : r∈S) {k : X→ℝ}
    (hk : Continuous k) (hi : InjOn k S) {c d : ℝ} (hkr : k '' S=Icc c d) (hcd : c<d)
    (hkl : k l=c) (hkr' : k r=d) :
    ∃ p q : ℝ→X, (arcEndpoints p u l ∧ arcEndpoints q v r ∨
                    arcEndpoints p u r ∧ arcEndpoints q v l) ∧
      Disjoint (p '' Icc 0 1) (q '' Icc 0 1) ∧
      p '' Icc 0 1 ∪ q '' Icc 0 1=(f '' Icc 0 1)\(S\{l,r}) := by
  obtain ⟨a,b,ha,hab,hb,H,hloc⟩ := arc_interval_location hf.1 hf.2.1 hS hC hP ⟨l,hl⟩
    (hf.2.2.1.symm ▸ hf0) (hf.2.2.2.symm ▸ hf1)
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.le hb.le
  have hm : MapsTo f (Icc a b) S := fun x hx => H ▸ mem_image_of_mem _ hx
  obtain ⟨hAB,hEnds⟩ := continuous_injective_interval_endpoints hab hcd
    (hk.comp_continuousOn (hf.1.mono hsub)) (hi.comp (hf.2.1.mono hsub) hm)
    (by calc (k∘f) '' Icc a b = k '' (f '' Icc a b) := (image_image k f _).symm
            _ = _ := by rw [H,hkr])
  have hA : a∈Icc (0:ℝ) 1 := ⟨ha.le,hab.trans hb.le⟩
  have hB : b∈Icc (0:ℝ) 1 := ⟨ha.le.trans hab,hb.le⟩
  have hfa := hm (show a∈Icc a b from ⟨le_rfl,hab⟩)
  have hfb := hm (show b∈Icc a b from ⟨hab,le_rfl⟩)
  have hEnds' : (f a=l ∧ f b=r) ∨ (f a=r ∧ f b=l) := hEnds.imp
    (fun h => ⟨hi hfa hl (h.1.trans hkl.symm),hi hfb hr (h.2.trans hkr'.symm)⟩)
    (fun h => ⟨hi hfa hr (h.1.trans hkr'.symm),hi hfb hl (h.2.trans hkl.symm)⟩)
  have he : ({l,r}:Set X)={f a,f b} := by
    rcases hEnds' with ⟨e,f⟩|⟨e,f⟩
    · rw [e,f]
    · rw [e,f]; ext z; simp [or_comm]
  have hloc' (t : ℝ) (ht : t∈Icc 0 1) : f t∈S\({l,r}:Set X) ↔ t∈Ioo a b := by
    rw [mem_diff,hloc _ ht,he]
    have hh : f t∈({f a,f b}:Set X) ↔ t=a ∨ t=b := by
      simp only [mem_insert_iff,mem_singleton_iff]
      exact ⟨fun h => h.imp (hf.2.1 ht hA) (hf.2.1 ht hB),
        fun h => h.imp (congrArg f) (congrArg f)⟩
    rw [hh]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨lt_of_le_of_ne h.1 (Ne.symm (fun e => h' (Or.inl e))),
        lt_of_le_of_ne h.2 (fun e => h' (Or.inr e))⟩
    · intro h
      exact ⟨⟨h.1.le,h.2.le⟩,fun H => H.elim h.1.ne' h.2.ne⟩
  obtain ⟨p,hpc,hpi,hp0,hp1,hpR⟩ := same_arc_image_oriented ha
    (hf.1.mono (Icc_subset_Icc_right hA.2)) (hf.2.1.mono (Icc_subset_Icc_right hA.2)) zero_lt_one
  obtain ⟨s,hsc,hsi,hs0,hs1,hsR⟩ := same_arc_image_oriented hb
    (hf.1.mono (Icc_subset_Icc_left hB.1)) (hf.2.1.mono (Icc_subset_Icc_left hB.1)) zero_lt_one
  obtain ⟨q,hqc,hqi,hq0,hq1,hqR⟩ := reverse_arc hsc hsi
  rw [hsR] at hqR
  refine ⟨p,q,?_,?_,?_⟩
  · exact hEnds'.imp (fun h => ⟨⟨hpc,hpi,hp0.trans hf.2.2.1,hp1.trans h.1⟩,
      ⟨hqc,hqi,hq0.trans (hs1.trans hf.2.2.2),hq1.trans (hs0.trans h.2)⟩⟩)
      (fun h => ⟨⟨hpc,hpi,hp0.trans hf.2.2.1,hp1.trans h.1⟩,
      ⟨hqc,hqi,hq0.trans (hs1.trans hf.2.2.2),hq1.trans (hs0.trans h.2)⟩⟩)
  · rw [hpR,hqR]
    apply disjoint_left.mpr
    rintro z ⟨t,ht,rfl⟩ ⟨s,hs,h⟩
    have H := hf.2.1 ⟨ht.1,ht.2.trans hA.2⟩ ⟨hB.1.trans hs.1,hs.2⟩ h.symm
    linarith [ht.2,hs.1]
  · rw [hpR,hqR,← image_union]
    ext x
    constructor
    · rintro ⟨t,(ht|ht),rfl⟩
      · have H : t∈Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hA.2⟩
        exact ⟨mem_image_of_mem f H,fun h => ((hloc' t H).mp h).1.not_ge ht.2⟩
      · have H : t∈Icc (0:ℝ) 1 := ⟨hB.1.trans ht.1,ht.2⟩
        exact ⟨mem_image_of_mem f H,fun h => ((hloc' t H).mp h).2.not_ge ht.1⟩
    · rintro ⟨⟨t,ht,rfl⟩,ht'⟩
      by_cases H : t≤a
      · exact ⟨t,Or.inl ⟨ht.1,H⟩,rfl⟩
      · by_cases H' : b≤t
        · exact ⟨t,Or.inr ⟨H',ht.2⟩,rfl⟩
        · exact (ht' ((hloc' _ ht).mpr ⟨lt_of_not_ge H,lt_of_not_ge H'⟩)).elim

#print axioms split_arc_at_door
end EndoJordan
