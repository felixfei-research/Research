import SpanLowerOscillation
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace BrownianSpan

noncomputable def componentMin (C : Set Lag) := sInf (Subtype.val '' C)
noncomputable def componentMax (C : Set Lag) := sSup (Subtype.val '' C)
noncomputable def componentWidth (C : Set Lag) := componentMax C-componentMin C

theorem component_min_le {C : Set Lag} {x : Lag} (hx : x∈C) : componentMin C≤(x:ℝ) :=
  csInf_le ⟨0,(by rintro _ ⟨y,_,rfl⟩; exact y.property.1)⟩ ⟨x,hx,rfl⟩
theorem component_le_max {C : Set Lag} {x : Lag} (hx : x∈C) : (x:ℝ)≤componentMax C :=
  le_csSup ⟨1,(by rintro _ ⟨y,_,rfl⟩; exact y.property.2)⟩ ⟨x,hx,rfl⟩

theorem component_closure_image_inside {C : Set Lag} (x : Lag) (hx : x∈closure C) :
    (x:ℝ)∈Icc (componentMin C) (componentMax C) := by
  have ht : x∈closure C := hx
  have hS : C⊆ Subtype.val ⁻¹' Icc (componentMin C) (componentMax C) :=
    fun _ hy=>⟨component_min_le hy,component_le_max hy⟩
  exact closure_minimal hS (isClosed_Icc.preimage continuous_subtype_val) ht

theorem component_right_of_nonmember {U C : Set Lag} {x z : Lag}
    (hC : LagComponent U C) (hx : x∈C) (hz : z∉U) (hxz : (x:ℝ)<(z:ℝ)) :
    componentMax C ≤ (z:ℝ) := by
  by_contra! h
  obtain ⟨z',hz',he⟩ := comp_contains_interval hC
    (show (z:ℝ)∈Ioo (componentMin C) (componentMax C) from ⟨(component_min_le hx).trans_lt hxz,h⟩)
  have : z'=z := Subtype.ext he
  exact hz ((component_data hC).2.1 (this ▸ hz'))

theorem component_left_of_nonmember {U C : Set Lag} {x z : Lag}
    (hC : LagComponent U C) (hx : x∈C) (hz : z∉U) (hxz : (z:ℝ)<(x:ℝ)) :
    (z:ℝ)≤componentMin C := by
  by_contra! h
  obtain ⟨z',hz',he⟩ := comp_contains_interval hC
    (show (z:ℝ)∈Ioo (componentMin C) (componentMax C) from ⟨h,hxz.trans_le (component_le_max hx)⟩)
  have : z'=z := Subtype.ext he
  exact hz ((component_data hC).2.1 (this ▸ hz'))

theorem open_interval_covered_by_component {U : Set Lag} {x lo hi : Lag}
    (hX : x∈U) (hl : (lo:ℝ)≤(x:ℝ)) (hh : (x:ℝ)≤(hi:ℝ))
    (hI : {z : Lag | (lo:ℝ)≤(z:ℝ) ∧ (z:ℝ)≤(hi:ℝ)}⊆U) :
    hi ∈ connectedComponentIn U x ∧ lo∈connectedComponentIn U x := by
  have h := (lag_segment_preconnected lo hi).subset_connectedComponentIn (x:=x)
    (show (lo:ℝ)≤(x:ℝ)∧(x:ℝ)≤(hi:ℝ) from ⟨hl,hh⟩) hI
  exact ⟨h ⟨hl.trans hh,le_rfl⟩,h ⟨le_rfl,hl.trans hh⟩⟩

def HitComponents (W : ℝ→ℝ) (pos : Bool) (ε a b : ℝ) :=
  {C : LongComponents W pos ε // ∃ x∈C.1, (x:ℝ)∈Ioo a b}

def LocalLongComponents (W : ℝ→ℝ) (pos : Bool) (ε a b : ℝ) :=
  {C : HitComponents W pos ε a b // closure C.1.1 ⊆ Subtype.val ⁻¹' Ioo a b}

theorem finite_long_components_at_positive {W : ℝ→ℝ} (hW : ContinuousOn W timeUnit)
    (pos : Bool) {ε : ℝ} (hε : 0<ε) : Finite (LongComponents W pos ε) := by
  have hh := dyadicLength_tendsto_zero.eventually_lt_const hε
  obtain ⟨n,hn⟩ := hh.exists
  rw [dyadicLength_eq_invScale] at hn
  have hcover : CoversLags W 0 (Finset.univ : Finset (CellIdx n)) := by
    intro h hh ha
    obtain ⟨i,hi⟩ := dyad_cover n h.property
    exact ⟨i,Finset.mem_univ _,hi⟩
  letI : Finite (LongComponents W pos (invScale n)) := (actual_component_count hW _ hcover pos).1
  let f : LongComponents W pos ε→LongComponents W pos (invScale n) :=
    fun C=>⟨C.1,⟨C.2.1,hn.trans C.2.2⟩⟩
  exact Finite.of_injective f (fun _ _ h=>Subtype.ext (congrArg (Subtype.val : LongComponents W pos (invScale n)→Set Lag) h))


theorem at_most_two_components_lost {W : ℝ→ℝ} {pos : Bool} {ε a b : ℝ}
    [Finite (HitComponents W pos ε a b)] :
    Nat.card (HitComponents W pos ε a b)≤Nat.card (LocalLongComponents W pos ε a b)+2 := by
  classical
  let S := HitComponents W pos ε a b
  let L := LocalLongComponents W pos ε a b
  letI : Finite L := Finite.of_injective (fun C : L => (C.1:S)) Subtype.val_injective
  let inside (C : S) := closure C.1.1 ⊆ Subtype.val ⁻¹' Ioo a b
  let left (C : S) := ∃ z∈closure C.1.1,(z:ℝ)≤a
  let enc (C : S) : L ⊕ Bool :=
    if h : inside C then Sum.inl ⟨C,h⟩ else Sum.inr (decide (left C))
  have hLeft {C : S} (h : left C) : a∈Ioo (componentMin C.1.1) (componentMax C.1.1) ∨
      (componentMin C.1.1≤a ∧ a<componentMax C.1.1) := by
    right
    obtain ⟨z,hz,hza⟩ := h
    obtain ⟨v,hv,hvab⟩ := C.2
    exact ⟨(component_closure_image_inside z hz).1.trans hza,hvab.1.trans_le (component_le_max hv)⟩
  have hSameLeft (C D : S) (hc : left C) (hd : left D) : C=D := by
    obtain ⟨z,hz,hza⟩ := hc
    obtain ⟨w,hw,hwa⟩ := hd
    obtain ⟨v,hv,hvJ⟩ := C.2
    obtain ⟨u,hu,huJ⟩ := D.2
    let p := (a+min (v:ℝ) (u:ℝ))/2
    have hp0 : a<p := by dsimp [p]; linarith only [lt_min hvJ.1 huJ.1]
    have hp1 : p<min (v:ℝ) (u:ℝ) := by dsimp [p]; linarith only [lt_min hvJ.1 huJ.1]
    have hpC : p∈Ioo (componentMin C.1.1) (componentMax C.1.1) :=
      ⟨((component_closure_image_inside z hz).1.trans hza).trans_lt hp0,
        (hp1.trans_le (min_le_left _ _)).trans_le (component_le_max hv)⟩
    have hpD : p∈Ioo (componentMin D.1.1) (componentMax D.1.1) :=
      ⟨((component_closure_image_inside w hw).1.trans hwa).trans_lt hp0,
        (hp1.trans_le (min_le_right _ _)).trans_le (component_le_max hu)⟩
    obtain ⟨x,hx,hxp⟩ := comp_contains_interval C.1.2.1 hpC
    obtain ⟨y,hy,hyp⟩ := comp_contains_interval D.1.2.1 hpD
    have hxy : x=y := Subtype.ext (hxp.trans hyp.symm)
    by_contra hn
    have hn' : C.1.1≠D.1.1 := fun h => hn (Subtype.ext (Subtype.ext h))
    exact (comp_disjoint C.1.2.1 D.1.2.1 hn').le_bot ⟨hx,hxy ▸ hy⟩
  have hRight (C : S) (hn : ¬inside C) (hl : ¬left C) :
      ∃ z∈closure C.1.1,b≤(z:ℝ) := by
    obtain ⟨z,hz,hJ⟩ := not_subset.1 hn
    refine ⟨z,hz,?_⟩
    by_contra! hh
    exact hJ ⟨lt_of_not_ge (fun hz'=>hl ⟨z,hz,hz'⟩),hh⟩
  have hSameRight (C D : S) (hc : ¬inside C) (hd : ¬inside D) (hlc : ¬left C) (hld : ¬left D) :
      C=D := by
    obtain ⟨z,hz,hzb⟩ := hRight C hc hlc
    obtain ⟨w,hw,hwb⟩ := hRight D hd hld
    obtain ⟨v,hv,hvJ⟩ := C.2
    obtain ⟨u,hu,huJ⟩ := D.2
    let p := (b+max (v:ℝ) (u:ℝ))/2
    have hp0 : p<b := by dsimp [p]; linarith only [max_lt hvJ.2 huJ.2]
    have hp1 : max (v:ℝ) (u:ℝ)<p := by dsimp [p]; linarith only [max_lt hvJ.2 huJ.2]
    have hpC : p∈Ioo (componentMin C.1.1) (componentMax C.1.1) :=
      ⟨(component_min_le hv).trans_lt ((le_max_left _ _).trans_lt hp1),
        hp0.trans_le (hzb.trans (component_closure_image_inside z hz).2)⟩
    have hpD : p∈Ioo (componentMin D.1.1) (componentMax D.1.1) :=
      ⟨(component_min_le hu).trans_lt ((le_max_right _ _).trans_lt hp1),
        hp0.trans_le (hwb.trans (component_closure_image_inside w hw).2)⟩
    obtain ⟨x,hx,hxp⟩ := comp_contains_interval C.1.2.1 hpC
    obtain ⟨y,hy,hyp⟩ := comp_contains_interval D.1.2.1 hpD
    have hxy : x=y := Subtype.ext (hxp.trans hyp.symm)
    by_contra hn
    have hn' : C.1.1≠D.1.1 := fun h => hn (Subtype.ext (Subtype.ext h))
    exact (comp_disjoint C.1.2.1 D.1.2.1 hn').le_bot ⟨hx,hxy ▸ hy⟩
  have hinj : Function.Injective enc := by
    intro C D h
    by_cases hc : inside C <;> by_cases hd : inside D <;> simp [enc,hc,hd] at h
    · exact congrArg (Subtype.val : L→S) h
    · by_cases hlc : left C
      · have hld : left D := by simpa [hlc] using h.symm
        exact hSameLeft C D hlc hld
      · have hld : ¬left D := by simpa [hlc] using h
        exact hSameRight C D hc hd hlc hld
  have h := Nat.card_le_card_of_injective enc hinj
  rw [Nat.card_sum,show Nat.card Bool=2 by simp [Nat.card_eq_fintype_card]] at h
  exact h

end BrownianSpan
